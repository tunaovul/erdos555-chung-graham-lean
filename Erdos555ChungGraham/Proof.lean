import Erdos555ChungGraham.Statement
import Erdos555ChungGraham.Counting
import Erdos555ChungGraham.Friendship
import Mathlib.Tactic

/-!
# Chung–Graham: `R_k(C₄) ≤ k² + k + 1` for `k ≥ 2`

Informal proof. Restricting a colouring of `K_m` to the first `n = k² + k + 1` vertices, we may
assume `m = n`; put `q = k² + k = n - 1`. Suppose there is no monochromatic `C₄`. For a colour `c`
let `G_c` be the graph of the edges of colour `c` and `d_c(x)` the degree of `x` in `G_c`.

1. (`ucn`) Two distinct vertices have at most one common neighbour in `G_c`: two common
   neighbours `w ≠ w'` of `x ≠ y` give the monochromatic 4-cycle `x w y w'`.
2. (`sum_deg_sq_le`) Double counting paths of length two `u - x - w` (with `u = w` allowed):
   `∑_x d_c(x)² = ∑_u ∑_w #(N_c(u) ∩ N_c(w)) ≤ ∑_u (d_c(u) + q)`, by 1 for `u ≠ w`.
3. (`sum_degree`) `∑_c d_c(x) = q` for every `x`, since every other vertex is joined to `x` in
   exactly one colour.
4. Hence `∑_c ∑_x (d_c(x) - (k+1))² = ∑∑ d² - 2(k+1) ∑∑ d + k n (k+1)²
   ≤ nq + knq - 2(k+1)nq + kn(k+1)² = n k (k+1) (1 + k - 2(k+1) + (k+1)) = 0`
   (using `q = k(k+1)`), so every `G_c` is `(k+1)`-regular.
5. A `(k+1)`-regular graph on `(k+1)k + 1` vertices with at most one common neighbour for each
   pair has exactly one for each pair (`regular_friendship`, `Counting.lean`), i.e. it is a
   regular friendship graph of degree `k + 1 ≥ 3`, which does not exist (friendship theorem,
   regular case: `FriendshipExcerpt.regular_friendship_false`, `Friendship.lean`). Contradiction.
-/

namespace Erdos555ChungGraham

open Erdos555 Finset SimpleGraph

/-- The graph of the edges of colour `c`. -/
def colorGraph {m k : ℕ} (χ : EdgeColoring m k) (c : Fin k) : SimpleGraph (Fin m) where
  Adj u x := u ≠ x ∧ χ.color u x = c
  symm := ⟨fun u x h => ⟨h.1.symm, by rw [χ.symm]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

instance {m k : ℕ} (χ : EdgeColoring m k) (c : Fin k) : DecidableRel (colorGraph χ c).Adj :=
  fun u x => inferInstanceAs (Decidable (u ≠ x ∧ χ.color u x = c))

lemma colorGraph_adj {m k : ℕ} (χ : EdgeColoring m k) (c : Fin k) (u x : Fin m) :
    (colorGraph χ c).Adj u x ↔ u ≠ x ∧ χ.color u x = c := Iff.rfl

lemma c4_adj_cases : ∀ a b : Fin (2 * 2), EvenCycleAdj 2 a b →
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) := by
  unfold EvenCycleAdj
  decide

/-- Step 1. -/
lemma ucn {m k : ℕ} (χ : EdgeColoring m k)
    (hno : ¬ ContainsMonochromaticCopy (EvenCycleAdj 2) χ) (c : Fin k) :
    UCN (colorGraph χ c) := by
  intro x y w w' hxy hxw hyw hxw' hyw'
  by_contra hww
  apply hno
  have e : ∀ {a b}, (colorGraph χ c).Adj a b → χ.color a b = c ∧ χ.color b a = c :=
    fun h => ⟨((colorGraph_adj ..).1 h).2, ((colorGraph_adj ..).1 h.symm).2⟩
  refine ⟨(![x, w, y, w'] : Fin 4 → Fin m), ?_, c, ?_⟩
  · have e1 := hxw.ne
    have e2 := hxw'.ne
    have e3 := hyw.ne
    have e4 := hyw'.ne
    intro a b
    fin_cases a <;> fin_cases b <;> simp <;> tauto
  · intro a b hab
    rcases c4_adj_cases a b hab with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h
    · exact (e hxw).1
    · exact (e hxw).2
    · exact (e hyw).2
    · exact (e hyw).1
    · exact (e hyw').1
    · exact (e hyw').2
    · exact (e hxw').2
    · exact (e hxw').1

lemma sum_ite_aux {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hq : Fintype.card V = q + 1) (u : V) (a : ℕ) :
    ∑ w, (if u = w then a else 1) = a + q := by
  rw [← Finset.add_sum_erase univ _ (mem_univ u), if_pos rfl]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => 1)]
  · simp [hq]
  · intro w hw
    rw [if_neg (Finset.ne_of_mem_erase hw).symm]

lemma degree_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    G.degree x = ∑ u, if G.Adj u x then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
  simp [adj_comm]

/-- Step 2. -/
lemma sum_deg_sq_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (hq : Fintype.card V = q + 1) (h : UCN G) :
    ∑ x, G.degree x ^ 2 ≤ ∑ x, G.degree x + (q + 1) * q := by
  calc ∑ x, G.degree x ^ 2
      = ∑ x, ∑ u, ∑ w, (if G.Adj u x then 1 else 0) * (if G.Adj w x then 1 else 0) := by
        simp_rw [degree_eq_sum, sq, Finset.sum_mul_sum]
    _ = ∑ u, ∑ w, ∑ x, (if G.Adj u x then 1 else 0) * (if G.Adj w x then 1 else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_comm
    _ ≤ ∑ u, ∑ w, (if u = w then G.degree u else 1) := by
        refine sum_le_sum fun u _ => sum_le_sum fun w _ => ?_
        by_cases huw : u = w
        · subst huw
          rw [if_pos rfl, degree_eq_sum]
          refine le_of_eq (sum_congr rfl fun x _ => ?_)
          by_cases hx : G.Adj u x
          · simp [hx, hx.symm]
          · have hx' : ¬ G.Adj x u := fun h' => hx h'.symm
            simp [hx, hx']
        · have : ∑ x, (if G.Adj u x then 1 else 0) * (if G.Adj w x then 1 else 0)
              = #(univ.filter fun x => G.Adj u x ∧ G.Adj w x) := by
            rw [Finset.card_filter]
            refine sum_congr rfl fun x _ => ?_
            by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj w x <;> simp [h1, h2]
          rw [this, if_neg huw]
          refine Finset.card_le_one.2 fun a ha b hb => ?_
          rw [mem_filter] at ha hb
          exact h u w a b huw ha.2.1 ha.2.2 hb.2.1 hb.2.2
    _ = ∑ u, (G.degree u + q) := by simp_rw [sum_ite_aux hq]
    _ = ∑ x, G.degree x + (q + 1) * q := by
        rw [sum_add_distrib]
        simp [hq]

/-- Step 3. -/
lemma sum_degree {q k : ℕ} (χ : EdgeColoring (q + 1) k) (x : Fin (q + 1)) :
    ∑ c, (colorGraph χ c).degree x = q := by
  simp_rw [degree_eq_sum]
  rw [sum_comm]
  have : ∀ u, ∑ c, (if (colorGraph χ c).Adj u x then 1 else 0) = if x = u then 0 else 1 := by
    intro u
    by_cases h : x = u
    · simp [h]
    · simp [colorGraph_adj, Ne.symm h, h]
  simp_rw [this]
  simpa using sum_ite_aux (V := Fin (q + 1)) (q := q) (by simp) x 0

/-- Step 4. -/
lemma regular {q k : ℕ} (hq : q = k ^ 2 + k) (χ : EdgeColoring (q + 1) k)
    (hno : ¬ ContainsMonochromaticCopy (EvenCycleAdj 2) χ) (c : Fin k) (x : Fin (q + 1)) :
    (colorGraph χ c).degree x = k + 1 := by
  have h1 : ∀ x, ∑ c, ((colorGraph χ c).degree x : ℤ) = q := fun x => by
    exact_mod_cast sum_degree χ x
  have h2 : ∀ c, ∑ x, ((colorGraph χ c).degree x : ℤ) ^ 2
      ≤ ∑ x, ((colorGraph χ c).degree x : ℤ) + (q + 1) * q := fun c => by
    exact_mod_cast sum_deg_sq_le (colorGraph χ c) (by simp) (ucn χ hno c)
  have hB : ∑ c, ∑ x, ((colorGraph χ c).degree x : ℤ) = (q + 1) * q := by
    rw [sum_comm]
    simp [h1]
  have hA : ∑ c, ∑ x, ((colorGraph χ c).degree x : ℤ) ^ 2 ≤ (q + 1) * q + k * ((q + 1) * q) := by
    calc _ ≤ ∑ c, (∑ x, ((colorGraph χ c).degree x : ℤ) + (q + 1) * q) :=
          sum_le_sum fun c _ => h2 c
      _ = _ := by
          rw [sum_add_distrib, hB]
          simp
  have hS : ∑ c, ∑ x, (((colorGraph χ c).degree x : ℤ) - (k + 1)) ^ 2 ≤ 0 := by
    have e : ∀ c x, (((colorGraph χ c).degree x : ℤ) - (k + 1)) ^ 2
        = ((colorGraph χ c).degree x : ℤ) ^ 2 - 2 * (k + 1) * ((colorGraph χ c).degree x : ℤ)
          + (k + 1) ^ 2 := fun c x => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hB, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hq' : (q : ℤ) = k ^ 2 + k := by exact_mod_cast hq
    push_cast
    rw [hq'] at hA ⊢
    nlinarith
  have hx : (((colorGraph χ c).degree x : ℤ) - (k + 1)) ^ 2 ≤ 0 :=
    le_trans (le_trans
      (single_le_sum (f := fun x => (((colorGraph χ c).degree x : ℤ) - (k + 1)) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ x))
      (single_le_sum (f := fun c => ∑ x, (((colorGraph χ c).degree x : ℤ) - (k + 1)) ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ c))) hS
  have h0 : ((colorGraph χ c).degree x : ℤ) - (k + 1) = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hx (sq_nonneg _))
  omega

lemma main {k : ℕ} (hk : 2 ≤ k) (χ : EdgeColoring (k ^ 2 + k + 1) k) :
    ContainsMonochromaticCopy (EvenCycleAdj 2) χ := by
  by_contra hno
  let G := colorGraph χ ⟨0, by omega⟩
  have hucn : UCN G := ucn χ hno _
  have hdeg : ∀ v, G.degree v = k + 1 := regular rfl χ hno _
  have hcard : Fintype.card (Fin (k ^ 2 + k + 1)) - 1 ≤ (k + 1) * (k + 1 - 1) := by
    simp only [Fintype.card_fin, Nat.add_sub_cancel]
    nlinarith
  obtain ⟨hreg, hfr⟩ := regular_friendship G (k + 1) (by omega) hucn (fun v => (hdeg v).ge) hcard
  refine FriendshipExcerpt.regular_friendship_false G (d := k + 1)
    ?_ hreg (by omega)
  intro v w hvw
  obtain ⟨u, hu⟩ := hfr v w hvw
  exact ⟨u, hu, fun u' hu' => hucn v w u' u hvw hu'.1 hu'.2 hu.1 hu.2⟩

theorem chung_graham : statement := by
  intro k hk m hm χ
  obtain ⟨emb, hinj, c, hc⟩ := main hk
    (⟨fun u v => χ.color (Fin.castLE hm u) (Fin.castLE hm v), fun u v => χ.symm _ _⟩ :
      EdgeColoring (k ^ 2 + k + 1) k)
  exact ⟨Fin.castLE hm ∘ emb, (Fin.castLE_injective hm).comp hinj, c, hc⟩

end Erdos555ChungGraham

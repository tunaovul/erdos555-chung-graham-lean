import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-!
# Double counting of paths of length two

`UCN G` says that two distinct vertices of `G` have at most one common neighbour, that is, `G`
has no 4-cycle. `regular_friendship` is the counting step of Parsons' upper bound: if every vertex
has degree at least `k` and `G` has at most `k(k - 1) + 1` vertices, then `G` is `k`-regular and
any two distinct vertices have exactly one common neighbour.

Both declarations are copied verbatim from `Erdos552Parsons/Proof.lean` in
https://github.com/tunaovul/erdos552-parsons-lean/tree/e6faec8999b4251e82826b6b628d734c1b966a3d
(lines 30 to 32 and 103 to 158). Only the namespace differs.
-/

namespace Erdos555ChungGraham

open SimpleGraph Finset

/-- Two distinct vertices have at most one common neighbour. -/
def UCN {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y w w', x ≠ y → G.Adj x w → G.Adj y w → G.Adj x w' → G.Adj y w' → w = w'

/-- Double counting of paths of length two. -/
lemma regular_friendship {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k) (hucn : UCN G) (hdeg : ∀ v, k ≤ G.degree v)
    (hcard : Fintype.card V - 1 ≤ k * (k - 1)) :
    (∀ v, G.degree v = k) ∧ ∀ a b, a ≠ b → ∃ w, G.Adj a w ∧ G.Adj b w := by
  let r : V → V × V → Prop := fun v p => G.Adj v p.1 ∧ G.Adj v p.2
  have dc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset V)) (t := (univ : Finset V).offDiag) r
  have hA : ∀ v, #(bipartiteAbove r (univ : Finset V).offDiag v)
      = G.degree v * (G.degree v - 1) := by
    intro v
    have : bipartiteAbove r (univ : Finset V).offDiag v = (G.neighborFinset v).offDiag := by
      ext ⟨a, b⟩
      simp only [bipartiteAbove, mem_filter, mem_offDiag, mem_univ, true_and, r,
        mem_neighborFinset]
      tauto
    rw [this, Finset.offDiag_card, Nat.mul_sub_one, card_neighborFinset_eq_degree]
  have hB : ∀ p ∈ (univ : Finset V).offDiag, #(bipartiteBelow r (univ : Finset V) p) ≤ 1 := by
    rintro ⟨a, b⟩ hp
    rw [Finset.card_le_one]
    intro w hw w' hw'
    simp only [bipartiteBelow, mem_filter, mem_univ, true_and, r, mem_offDiag] at hw hw' hp
    exact hucn a b w w' hp hw.1.symm hw.2.symm hw'.1.symm hw'.2.symm
  have h1 : ∑ _v : V, k * (k - 1) ≤ ∑ v : V, G.degree v * (G.degree v - 1) :=
    Finset.sum_le_sum fun v _ => Nat.mul_le_mul (hdeg v) (Nat.sub_le_sub_right (hdeg v) 1)
  have h2 : ∑ p ∈ (univ : Finset V).offDiag, #(bipartiteBelow r (univ : Finset V) p)
      ≤ ∑ _p ∈ (univ : Finset V).offDiag, 1 := Finset.sum_le_sum hB
  have hoff : ∑ _p ∈ (univ : Finset V).offDiag, 1
      = Fintype.card V * (Fintype.card V - 1) := by
    rw [← Finset.card_eq_sum_ones, Finset.offDiag_card, Nat.mul_sub_one, Finset.card_univ]
  have hconst : ∑ _v : V, k * (k - 1) = Fintype.card V * (k * (k - 1)) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hdc : ∑ v : V, G.degree v * (G.degree v - 1)
      = ∑ p ∈ (univ : Finset V).offDiag, #(bipartiteBelow r (univ : Finset V) p) := by
    rw [← dc]; exact Finset.sum_congr rfl fun v _ => (hA v).symm
  have h3 : Fintype.card V * (Fintype.card V - 1) ≤ Fintype.card V * (k * (k - 1)) :=
    Nat.mul_le_mul_left _ hcard
  have eq1 : ∑ _v : V, k * (k - 1) = ∑ v : V, G.degree v * (G.degree v - 1) := by omega
  have eq2 : ∑ p ∈ (univ : Finset V).offDiag, #(bipartiteBelow r (univ : Finset V) p)
      = ∑ _p ∈ (univ : Finset V).offDiag, 1 := by omega
  constructor
  · intro v
    have hv := (Finset.sum_eq_sum_iff_of_le (fun v _ =>
      Nat.mul_le_mul (hdeg v) (Nat.sub_le_sub_right (hdeg v) 1))).1 eq1 v (mem_univ v)
    by_contra hne
    have hlt : k + 1 ≤ G.degree v := by have := hdeg v; omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h5 : (j + 1 + 1) * (j + 1) ≤ G.degree v * (G.degree v - 1) :=
      Nat.mul_le_mul hlt (by omega)
    simp only [Nat.add_sub_cancel] at hv
    nlinarith
  · intro a b hab
    have hp := (Finset.sum_eq_sum_iff_of_le hB).1 eq2 (a, b) (by simp [hab])
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (by rw [hp]; exact one_pos)
    simp only [bipartiteBelow, mem_filter, mem_univ, true_and, r] at hw
    exact ⟨w, hw.1.symm, hw.2.symm⟩

end Erdos555ChungGraham

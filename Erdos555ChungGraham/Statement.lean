import FormalConjectures.ErdosProblems.«555»

/-!
# Chung–Graham, `R_k(C₄) ≤ k² + k + 1` for `k ≥ 2` (the solved part of Erdős #555)

For every `k ≥ 2` and every `m ≥ k² + k + 1`, every `k`-colouring of the edges of `K_m` contains a
monochromatic 4-cycle (as a subgraph, not necessarily induced).

The statement uses the definitions of google-deepmind/formal-conjectures at commit
54914c8e4fcb429392af49d784274db329ae9feb, `FormalConjectures/ErdosProblems/555.lean`:
`Erdos555.EdgeColoring`, `Erdos555.ContainsMonochromaticCopy` and `Erdos555.EvenCycleAdj` (with
`n = 2`, i.e. `C₄`). formal-conjectures states only the open question `erdos_555`.

Encoding: a colouring is `EdgeColoring m k` (a symmetric `Fin m → Fin m → Fin k`; diagonal
values are irrelevant because `C₄` has no loops). A monochromatic `C₄` is an injective
`emb : Fin 4 → Fin m` and a colour `c` with all four cycle edges `emb i, emb (i+1)` coloured `c`.
Stating it for every `m ≥ k² + k + 1` (not only `m = k² + k + 1`) matches "provided only that
`r ≥ r(G; k)`" in the paper and directly gives `r ≤ k² + k + 1` for `IsEvenCycleRamseyNumber k 2 r`.

Edge cases:
* `k = 1` is excluded and the bound is false there (`k² + k + 1 = 3`, `K_3` has no `C₄`,
  `R_1(C₄) = 4`), checked below. erdosproblems.com/555 and Radziszowski's survey *Small Ramsey
  numbers* (DS1.18, §6.3.2(b)) state the bound for all `k ≥ 1`. The paper has `k > 1`.
* `k = 0` is excluded (no colourings exist for `m ≥ 1`, so it would hold vacuously).
* Known values: `R_2(C₄) = 6 ≤ 7`, `R_3(C₄) = 11 ≤ 13`, `R_4(C₄) = 18 ≤ 21`.

## References

* F. R. K. Chung and R. L. Graham, *On multicolor Ramsey numbers for complete bipartite graphs*,
  J. Combin. Theory Ser. B 18 (1975), 164–169, Corollary 1: `r(K_{2,2}; k) ≤ k² + k + 1` for
  `k > 1`, where `r(G; k)` is the least integer such that any `k`-colouring of the edges of `K_r`
  has a monochromatic subgraph isomorphic to `G` "provided only that `r ≥ r(G; k)`". The paper
  states Corollary 1 after Theorem 2 (`r(K_{2,t}; k) ≤ (t-1)k² + k + 2`) as obtainable "by a
  refinement of this argument" and gives no proof.
* F. R. K. Chung, *On triangular and cyclic Ramsey numbers with k colors*, in Graphs and
  Combinatorics, Lecture Notes in Math. 406, Springer, 1974, Theorem 5: the earliest written proof of
  the bound that we know of, by a counting argument whose equality case is ruled out by the friendship theorem.
-/

namespace Erdos555ChungGraham

open Erdos555

def statement : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ m : ℕ, k ^ 2 + k + 1 ≤ m →
    ∀ χ : EdgeColoring m k, ContainsMonochromaticCopy (EvenCycleAdj 2) χ

/- Sanity checks. -/

/-- The statement bounds formal-conjectures' Ramsey number: `R_k(C₄) ≤ k² + k + 1` whenever it
exists. -/
example (h : statement) {k r : ℕ} (hk : 2 ≤ k) (hr : IsEvenCycleRamseyNumber k 2 r) :
    r ≤ k ^ 2 + k + 1 :=
  hr.2.2 (h k hk _ le_rfl)

/-- `k = 1` must be excluded: one colour on `K_3` has no `C₄` (there is no injection
`Fin 4 → Fin 3`). -/
example : ¬ ∀ χ : EdgeColoring (1 ^ 2 + 1 + 1) 1,
    ContainsMonochromaticCopy (EvenCycleAdj 2) χ := by
  intro h
  obtain ⟨emb, hinj, -⟩ := h ⟨fun _ _ => 0, fun _ _ => rfl⟩
  have := Fintype.card_le_of_injective emb hinj
  simp at this

/-- `EvenCycleAdj 2` is exactly the adjacency of Mathlib's `cycleGraph 4`. -/
example : ∀ a b : Fin (2 * 2), EvenCycleAdj 2 a b ↔ (SimpleGraph.cycleGraph 4).Adj a b := by
  unfold EvenCycleAdj
  decide

/-- The quantifier over colourings is not vacuous for `k ≥ 1`. -/
example (k m : ℕ) (hk : 1 ≤ k) : Nonempty (EdgeColoring m k) :=
  ⟨⟨fun _ _ => ⟨0, hk⟩, fun _ _ => rfl⟩⟩

end Erdos555ChungGraham

# Chung and Graham's bound R_k(C4) ≤ k² + k + 1 in Lean 4

[![Lean Action CI](https://github.com/tunaovul/erdos555-chung-graham-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/tunaovul/erdos555-chung-graham-lean/actions/workflows/lean_action_ci.yml)

A complete Lean 4 / Mathlib proof of a bound of F. R. K. Chung and R. L. Graham (1975) on the
multicolour Ramsey number of the 4-cycle, from [Erdős problem #555](https://www.erdosproblems.com/555):
$R_k(C_4) \le k^2 + k + 1$ for every $k \ge 2$. Chung and Graham state this bound as a
corollary without proof. The earliest written proof we know of is in an earlier paper of Chung (1974). The
question of problem #555, the exact value of $R_k(C_{2n})$, is open.

## The theorem

$R_k(C_4)$ is the least $m$ such that every colouring of the edges of the complete graph $K_m$
with $k$ colours contains a monochromatic 4-cycle.

For every $k \ge 2$ and every $m \ge k^2 + k + 1$, every $k$-colouring of the edges of $K_m$
contains a monochromatic 4-cycle. So $R_k(C_4) \le k^2 + k + 1$.

For $k = 2, 3, 4$ the bound is $7$, $13$ and $21$, and the known values are $R_2(C_4) = 6$,
$R_3(C_4) = 11$ and $R_4(C_4) = 18$. The bound is false for $k = 1$, since one colour on $K_3$
has no 4-cycle and $R_1(C_4) = 4$. Chung and Graham state it for $k > 1$. The problem page and
Radziszowski's survey of small Ramsey numbers (DS1.18, section 6.3.2(b)) state it for all
$k \ge 1$.

```lean
def statement : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ m : ℕ, k ^ 2 + k + 1 ≤ m →
    ∀ χ : EdgeColoring m k, ContainsMonochromaticCopy (EvenCycleAdj 2) χ

theorem Erdos555ChungGraham.chung_graham : Erdos555ChungGraham.statement
```

`EdgeColoring`, `ContainsMonochromaticCopy` and `EvenCycleAdj` are the definitions of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
for Erdős #555. `EdgeColoring m k` is a symmetric map `Fin m → Fin m → Fin k`.
`EvenCycleAdj 2` is the adjacency of the 4-cycle on `Fin 4`. `ContainsMonochromaticCopy` asks
for an injective map from the four cycle vertices to `Fin m` and a colour that all four cycle
edges get. The copy is a subgraph, not necessarily induced. The statement says that every $m$
from $k^2 + k + 1$ on has this property, so it does not depend on how an infimum of an empty set
is defined. `Erdos555ChungGraham/Statement.lean` also checks that it gives $r \le k^2 + k + 1$
for any $r$ with formal-conjectures' `IsEvenCycleRamseyNumber k 2 r`, and that it fails at
$k = 1$.

## Background

Erdős problem #555 asks to determine $R_k(C_{2n})$, the least $m$ such that every $k$-colouring
of the edges of $K_m$ contains a monochromatic cycle of length $2n$. It is open. This repository
does not settle it.

Chung and Graham studied multicolour Ramsey numbers of complete bipartite graphs, and
$C_4 = K_{2,2}$. Their Theorem 2 gives $R_k(K_{2,t}) \le (t - 1)k^2 + k + 2$, which is
$k^2 + k + 2$ for $t = 2$. Their Corollary 1 improves this by one for $C_4$. The paper says it
follows by a refinement of the argument for Theorem 2 and gives no proof. Their Theorem 3 gives
$R_k(C_4) > k^2 - k + 1$ when $k - 1$ is a prime power.

The earliest written proof of the bound that we know of is Theorem 5 of F. R. K. Chung, *On triangular and cyclic
Ramsey numbers with k colors* (1974). It is a counting argument whose equality case is ruled out
by the friendship theorem. The Lean proof here follows the same idea.

## The proof

Let $n = k^2 + k + 1$. A colouring of $K_m$ with $m \ge n$ restricts to a colouring of $K_n$, so
it is enough to treat $m = n$. Suppose a $k$-colouring of $K_n$ has no monochromatic 4-cycle. For
a colour $c$ let $G_c$ be the graph of the edges of colour $c$ and $d_c(x)$ the degree of $x$ in
$G_c$.

1. $G_c$ has no 4-cycle, so two distinct vertices have at most one common neighbour in $G_c$.
2. Count the paths $u - x - w$ of length two in $G_c$, with $u = w$ allowed, by their middle
   vertex and by their ends. This gives $\sum_x d_c(x)^2 \le \sum_x d_c(x) + n(n - 1)$.
3. Every vertex is joined to each of the other $n - 1 = k(k + 1)$ vertices in exactly one colour,
   so $\sum_c d_c(x) = k(k + 1)$ for every $x$.
4. Summing 2 over the $k$ colours and using 3 gives
   $\sum_c \sum_x (d_c(x) - (k + 1))^2 \le 0$. So every $G_c$ is $(k + 1)$-regular.
5. A $(k + 1)$-regular graph on $k(k + 1) + 1$ vertices in which two distinct vertices have at
   most one common neighbour has exactly one common neighbour for every pair. This is the same
   double counting, now with equality.
6. Friendship. A $d$-regular graph with $d \ge 3$ in which any two distinct vertices have exactly
   one common neighbour does not exist. This is the regular case of the friendship theorem of
   Erdős, Rényi and Sós. The proof reduces the adjacency matrix modulo a prime factor of $d - 1$
   and compares two computations of a trace. Here $d = k + 1 \ge 3$ because $k \ge 2$, which
   gives the contradiction.

The proof is `Erdos555ChungGraham.chung_graham` in `Erdos555ChungGraham/Proof.lean` (200 lines).
Step 5 is `regular_friendship` in `Erdos555ChungGraham/Counting.lean` (83 lines). That lemma and
the definition `UCN` are copied verbatim from the proof of Parsons' theorems in
[erdos552-parsons-lean](https://github.com/tunaovul/erdos552-parsons-lean/tree/e6faec8999b4251e82826b6b628d734c1b966a3d),
where they serve the same purpose. Step 6 is in `Erdos555ChungGraham/Friendship.lean`
(207 lines), the file of that repository with a new namespace. It is an excerpt of mathlib's
[`Archive/Wiedijk100Theorems/FriendshipGraphs.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Archive/Wiedijk100Theorems/FriendshipGraphs.lean)
by Aaron Anderson, Jalex Stark and Kyle Miller, with its copyright header. Mathlib's `Archive` is
not part of the library that other projects can import, so the lemmas leading to
`Friendship.false_of_three_le_degree` are copied verbatim. New in that file are the title and the
description (lines 10 to 18), the namespace (line 21) and the final theorem
`regular_friendship_false` (lines 193 to 207), which restates the result for any graph with
decidable adjacency.

The only axioms used are the standard three:

```
'check' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Building

Requires [elan](https://github.com/leanprover/elan). The project pins Lean and depends on
formal-conjectures, which brings in Mathlib.

```bash
lake exe cache get
lake build
lake env lean Check.lean
```

CI runs the same steps and fails unless the list of axioms is exactly the three above.

## How it was made

This proof was produced by Claude agents (Anthropic) in a workflow I set up. I chose the target
and approved the Lean statement before any proving began. The agents read the paper and checked
the statement against known small values. The proof was then written by an agent that was given
only the statement, in a copy of the workspace without the literature notes. It reused the
counting lemma and the friendship excerpt from the earlier proof of Parsons' theorems. The
workflow has four fixed rules:

- An approved statement is locked and never edited during proving.
- A proof counts only when Lean's kernel accepts it.
- The final theorem may use only the three standard axioms.
- Public proof repositories are searched for earlier formalizations before anything is published.

The mathematics is Chung's (1974), and the friendship argument is from mathlib. This repository
contributes the formal proof, not a new proof. It is the first Lean proof of this bound that we
know of (searched 2026-12-14). Corrections are welcome.

## Related formalizations

- formal-conjectures states the open question as `Erdos555.erdos_555` in
  [`FormalConjectures/ErdosProblems/555.lean`](https://github.com/google-deepmind/formal-conjectures/blob/54914c8e4fcb429392af49d784274db329ae9feb/FormalConjectures/ErdosProblems/555.lean).
  It has no statement of the Chung–Graham bound. The statement here uses its definitions.
- [erdos552-parsons-lean](https://github.com/tunaovul/erdos552-parsons-lean) proves Parsons'
  theorems on $R(C_4, K_{1,n})$ (Erdős #552). Its upper bound uses the same double counting and
  friendship step.

## References

- F. R. K. Chung, *On triangular and cyclic Ramsey numbers with k colors*, in Graphs and
  Combinatorics, Lecture Notes in Math. 406, Springer, 1974, Theorem 5.
- F. R. K. Chung and R. L. Graham, *On multicolor Ramsey numbers for complete bipartite graphs*,
  J. Combin. Theory Ser. B 18 (1975), 164–169, Corollary 1 (and Theorems 2 and 3).
- P. Erdős, A. Rényi and V. T. Sós, *On a problem of graph theory*, Studia Sci. Math. Hungar. 1
  (1966), 215–235. (The friendship theorem.)
- S. P. Radziszowski, *Small Ramsey numbers*, Electron. J. Combin., Dynamic Survey DS1.18.
  (The values of $R_k(C_4)$ for $k \le 4$, and section 6.3.2(b).)
- [Erdős problem #555](https://www.erdosproblems.com/555)

## License

Apache License 2.0. `Erdos555ChungGraham/Friendship.lean` keeps the copyright notice of its mathlib
authors and is under the same license.

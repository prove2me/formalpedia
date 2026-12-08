-- Prove2me | Definitions.hex_cb.hex_da.Def_InfoCausalityGW_Ghostworld
-- name    : InfoCausalityGW_Ghostworld
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:05.419144+00:00
-- url     : https://prove2.me/theorems/cbdaebd9-1734-5f39-b59d-5875f859cde6
-- title:
--   Ghostworld correlations GW_n (Definition 1)
-- statement:
--   **Definition 1.** A bipartite behaviour $P$ belongs to $GW_n$ if there are two $(n+2)$-partite non-signalling behaviours $Q_A$ ($n+1$ copies of Alice, one Bob) and $Q_B$ (one Alice, $n+1$ copies of Bob) with
--   $$\sum_{a_1,\dots,a_n}q_A(\mathbf a,b|\mathbf x,y)=p(a_0,b|x_0,y),\qquad \sum_{b_1,\dots,b_n}q_B(a,\mathbf b|x,\mathbf y)=p(a,b_0|x,y_0)\quad(4)$$
--   for all inputs, $Q_A$ invariant under permutations of the pairs $(a_i,x_i)$ and $Q_B$ under permutations of $(b_i,y_i)$.
--
--   An $(n+2)$-partite behaviour is *non-signalling across every bipartition* when it is nonnegative, normalized, and for every subset of parties the marginal is independent of the inputs of the other parties; for $Q_A$ the subsets are a set $S$ of Alice-copies with or without Bob (two clauses).
--
--   **Formalization Note** $Q_B$ is written as an $A$-side extension of $P^{\mathrm{swap}}$ (Bob's copies first), which is the same object with the arguments reordered.
-- source:
--   arXiv:2610.06604v1, Definition 1, p. 3

import Mathlib
import Definitions.hex_e8.hex_60.Def_InfoCausalityGW_Behavior

/-!
# Ghostworld correlations `GW_n` (Definition 1)

Pompili and Weilenmann, arXiv:2610.06604v1, Definition 1 (p. 3) and Appendix A (p. 13).

An `(n+2)`-partite extension of a bipartite behaviour `P` on Alice's side has `n + 1` copies of
Alice (inputs `x : Fin (n+1) → IA`, outputs `a : Fin (n+1) → OA`) and one Bob:
`Q a b x y = q_A(a, b | x, y)`. The `B`-side extension `q_B` is the `A`-side extension of the
behaviour with the roles of the parties exchanged (`Behavior.swap`).
-/

namespace InfoCausalityGW

open scoped BigOperators

noncomputable section

open Classical

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]

/-- An `(n+2)`-partite behaviour with `n+1` parties of type `(IA, OA)` and one of type `(IB, OB)`.
-/
abbrev ExtBehavior (n : ℕ) (IA IB OA OB : Type) : Type :=
  (Fin (n + 1) → OA) → OB → (Fin (n + 1) → IA) → IB → ℝ

/-- `Q` is a normalized `(n+2)`-partite behaviour that is non-signalling across every
bipartition: it is nonnegative, normalized for every input tuple, and for every set `S` of the
`n+1` copies the marginal of the parties in `S` together with the last party is independent of
the inputs of the copies outside `S` (first clause), and the marginal of the parties in `S`
alone is independent of the inputs of all the other parties (second clause). These two clauses
cover every subset of the `n+2` parties. -/
def IsMultiNS {n : ℕ} (Q : ExtBehavior n IA IB OA OB) : Prop :=
  (∀ a b x y, 0 ≤ Q a b x y) ∧
  (∀ x y, ∑ a, ∑ b, Q a b x y = 1) ∧
  (∀ (S : Finset (Fin (n + 1))) (x x' : Fin (n + 1) → IA), (∀ i ∈ S, x i = x' i) →
    ∀ (a₀ : Fin (n + 1) → OA) (b : OB) (y : IB),
      ∑ a, (if ∀ i ∈ S, a i = a₀ i then Q a b x y else 0) =
        ∑ a, (if ∀ i ∈ S, a i = a₀ i then Q a b x' y else 0)) ∧
  (∀ (S : Finset (Fin (n + 1))) (x x' : Fin (n + 1) → IA), (∀ i ∈ S, x i = x' i) →
    ∀ (a₀ : Fin (n + 1) → OA) (y y' : IB),
      ∑ a, (if ∀ i ∈ S, a i = a₀ i then ∑ b, Q a b x y else 0) =
        ∑ a, (if ∀ i ∈ S, a i = a₀ i then ∑ b, Q a b x' y' else 0))

/-- `Q` is invariant under every permutation `σ` of the `n+1` copies acting jointly on the pairs
`(a_i, x_i)`. -/
def IsSymmetric {n : ℕ} (Q : ExtBehavior n IA IB OA OB) : Prop :=
  ∀ (σ : Equiv.Perm (Fin (n + 1))) a b x y, Q (a ∘ σ) b (x ∘ σ) y = Q a b x y

/-- Marginal condition (4): summing out the copies `1, …, n` gives `P` on copy `0`,
`∑_{a_1,…,a_n} q(a, b | x, y) = p(a_0, b | x_0, y)` for all `x`. -/
def IsExtensionOf {n : ℕ} (Q : ExtBehavior n IA IB OA OB)
    (P : Behavior IA IB OA OB) : Prop :=
  ∀ (a₀ : OA) (b : OB) (x : Fin (n + 1) → IA) (y : IB),
    ∑ a, (if a 0 = a₀ then Q a b x y else 0) = P a₀ b (x 0) y

/-- `Q` is a symmetric non-signalling extension of `P` with `n` extra copies of the first party
(the conditions on `q_A` in Definition 1). -/
def IsSymNSExtension {n : ℕ} (Q : ExtBehavior n IA IB OA OB)
    (P : Behavior IA IB OA OB) : Prop :=
  IsMultiNS Q ∧ IsSymmetric Q ∧ IsExtensionOf Q P

/-- **Ghostworld correlations** `GW_n` (Definition 1): `P ∈ GW n` iff `P` has a symmetric
`(n+2)`-partite non-signalling extension `q_A` with `n+1` copies of Alice and one of Bob, and a
symmetric `(n+2)`-partite non-signalling extension `q_B` with one Alice and `n+1` copies of Bob
(written as an extension of `P.swap`), both satisfying the marginal condition (4). -/
def GW (n : ℕ) : Set (Behavior IA IB OA OB) :=
  {P | (∃ QA : ExtBehavior n IA IB OA OB, IsSymNSExtension QA P) ∧
       (∃ QB : ExtBehavior n IB IA OB OA, IsSymNSExtension QB P.swap)}

end

end InfoCausalityGW



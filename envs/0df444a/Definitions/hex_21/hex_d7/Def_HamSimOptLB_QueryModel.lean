-- Prove2me | Definitions.hex_21.hex_d7.Def_HamSimOptLB_QueryModel
-- name    : HamSimOptLB_QueryModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:38.501492+00:00
-- url     : https://prove2.me/theorems/21d7ab30-3cb4-5626-8a2c-d9ece6f8e0ec
-- title:
--   Randomized adaptive classical query algorithms that output a quantum channel (Definition B.5)
-- statement:
--   A **quantum channel** on a register is given by Kraus operators $K_1,\dots,K_n$ with $\sum_iK_i^\dagger K_i=I$, acting as $\rho\mapsto\sum_iK_i\rho K_i^\dagger$ (in finite dimension every completely positive trace-preserving map has this form).
--
--   A **deterministic adaptive classical query algorithm** with queries in $I$ and answers in $A$ is a decision tree: a leaf outputs a quantum channel; a query node asks the oracle at some $i\in I$ and continues with the subtree for the answer it receives. Queries are classical, never in superposition. The algorithm **makes at most $Q$ queries** if every root-to-leaf path has at most $Q$ query nodes. Run against an oracle $O:I\to A$, the tree reaches one leaf, whose channel is its output.
--
--   A **randomized algorithm** is a finitely supported probability distribution $(p_r)$ over such trees (its internal randomness). Against $O$ its output channel is $\mathcal E_O=\sum_rp_r\,\mathcal E_{\mathrm{run}(r,O)}$, the average over the internal randomness of the leaf channels reached; so, conditioned on a transcript, the output depends only on the transcript and the internal randomness (Definition B.5, p. 9).
-- source:
--   A. Zlokapa, R. R. Allen, A. W. Harrow, Optimal Lower Bounds for Hamiltonian Simulation, arXiv:2607.19852v1, Definition B.5, p. 9

import Mathlib
import Definitions.hex_71.hex_61.Def_HamSimOptLB_Basic

/-!
# Randomized adaptive classical query algorithms that output a quantum channel

Zlokapa, Allen, Harrow, *Optimal Lower Bounds for Hamiltonian Simulation*, arXiv:2607.19852v1,
Definition B.5, p. 9 (classical oracle access), used by Theorem 2 (p. 3) and Lemmas 4, 8, 9.

* A quantum channel on the register `X` is given by Kraus operators `K_1, …, K_n` with
  `∑ K_i† K_i = I`, acting as `ρ ↦ ∑ K_i ρ K_i†` (in finite dimension every completely positive
  trace-preserving map has this form).
* A deterministic adaptive algorithm with queries in `I` and oracle answers in `A` is a decision
  tree: a leaf outputs a channel; a query node asks `i : I` and continues with the subtree of the
  answer. Queries are classical (never in superposition). It makes at most `Q` queries if every
  root-to-leaf path has at most `Q` query nodes.
* A randomized algorithm is a finitely supported probability distribution over such trees (its
  internal randomness). Against an oracle `O : I → A` its output channel is the average, over the
  internal randomness, of the leaf channels reached; so the output depends only on the transcript
  and the internal randomness.
-/

namespace HamSimOptLB

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A quantum channel on the register `X`, in Kraus form: `∑ K_i† K_i = I`. -/
structure KrausChannel (X : Type) [Fintype X] [DecidableEq X] where
  /-- Number of Kraus operators. -/
  n : ℕ
  /-- The Kraus operators. -/
  K : Fin n → Op X
  trace_preserving : ∑ i, (K i)ᴴ * K i = 1

/-- The action `ρ ↦ ∑ K_i ρ K_i†` of a channel. -/
def KrausChannel.apply (Φ : KrausChannel X) (ρ : Op X) : Op X :=
  ∑ i, Φ.K i * ρ * (Φ.K i)ᴴ

/-- A deterministic adaptive classical query algorithm with queries `I`, answers `A` and outputs
in `C`, as a decision tree. -/
inductive QTree (I A C : Type) where
  /-- Stop and output `c`. -/
  | leaf (c : C)
  /-- Query the oracle at `i` and continue with `next (answer)`. -/
  | query (i : I) (next : A → QTree I A C)

/-- Every root-to-leaf path of the tree has at most `Q` query nodes. -/
def QTree.DepthLE {I A C : Type} : QTree I A C → ℕ → Prop
  | .leaf _, _ => True
  | .query _ _, 0 => False
  | .query _ next, Q + 1 => ∀ x, (next x).DepthLE Q

/-- The output of the tree run against the oracle `O`. -/
def QTree.run {I A C : Type} (O : I → A) : QTree I A C → C
  | .leaf c => c
  | .query i next => (next (O i)).run O

/-- A randomized adaptive classical query algorithm outputting a quantum channel on `X`: a finitely
supported probability distribution `p` over decision trees. -/
structure QueryAlgorithm (I A X : Type) [Fintype X] [DecidableEq X] where
  /-- Number of values of the internal randomness. -/
  k : ℕ
  /-- Probabilities of the values of the internal randomness. -/
  p : Fin k → ℝ
  /-- The decision tree used for each value of the internal randomness. -/
  tree : Fin k → QTree I A (KrausChannel X)
  nonneg : ∀ r, 0 ≤ p r
  sum_eq_one : ∑ r, p r = 1

/-- The algorithm makes at most `Q` queries on every run. -/
def QueryAlgorithm.MakesAtMost {I A : Type} (alg : QueryAlgorithm I A X) (Q : ℕ) : Prop :=
  ∀ r, (alg.tree r).DepthLE Q

/-- The output channel `E_O(ρ) = ∑_r p_r E_{run(r, O)}(ρ)` of the algorithm run against the oracle
`O`, averaged over the internal randomness. -/
def QueryAlgorithm.output {I A : Type} (alg : QueryAlgorithm I A X) (O : I → A) (ρ : Op X) :
    Op X :=
  ∑ r, ((alg.p r : ℝ) : ℂ) • ((alg.tree r).run O).apply ρ

end HamSimOptLB



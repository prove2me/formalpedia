-- Prove2me | Definitions.hex_c5.hex_fc.Def_AlgoMonoculture_AlgorithmicPlayer
-- name    : AlgoMonoculture_AlgorithmicPlayer
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:57.36849+00:00
-- url     : https://prove2.me/theorems/c5fc1cdb-781c-5207-bfe8-b3bec64d6391
-- title:
--   Algorithmic players, Definition 2 (agreement and self-agreement rate), deterministic algorithms
-- statement:
--   - **Algorithmic player** (Section 2). An algorithmic player is a map $\mathcal A:M\to\Delta(A)$. It sends each input $m$ in a set $M$ of valid inputs to a probability distribution $\mathcal A(m)$ over the actions.
--   - **Definition 2.** Let $(\mathcal A,m)$ and $(\mathcal A',m')$ be two algorithm–input pairs. Their **agreement rate** is the probability that independent draws from $\mathcal A(m)$ and $\mathcal A'(m')$ coincide. This is the inner product
--   $$\mathcal A(m)\cdot\mathcal A'(m')=\sum_{a\in A}\mathcal A(m)(a)\,\mathcal A'(m')(a).$$
--   The **self-agreement rate** of $(\mathcal A,m)$ is the agreement rate of $(\mathcal A,m)$ with itself.
--   - **Deterministic algorithm** (Corollary 1). A deterministic algorithm is a map $f:M\to A$. It is deployed as the algorithmic player whose output on input $m$ is the point mass at $f(m)$.
--
--   **Formalization Note.** The two algorithmic players may have different input sets $M$ and $M'$. The agreement rate is defined as the inner product the paper gives, separately from any game payoff.
-- source:
--   Gonzalo Ballestero, Hadi Hosseini, Samarth Khanna and Ran I. Shorrer, Strategic Algorithmic Monoculture: Experimental Evidence from Coordination Games, arXiv:2604.09502v3, Section 2, p. 9 (PDF 10), Definition 2; Corollary 1

import Mathlib

namespace AlgoMonoculture

/-- An algorithmic player (arXiv:2604.09502v3, Section 2, p. 9, PDF 10): a map `A : M → Δ(A)` from
the set `M` of (valid) inputs to probability distributions over the action set, each `dist m` a
probability vector on `Act`. -/
structure AlgorithmicPlayer (M Act : Type*) [Fintype Act] where
  /-- the distribution `A(m)` over actions produced on input `m` -/
  dist : M → Act → ℝ
  /-- every output is a probability distribution -/
  dist_mem : ∀ m, dist m ∈ stdSimplex ℝ Act

namespace AlgorithmicPlayer

variable {M M' Act : Type*} [Fintype Act]

/-- Definition 2 (p. 9, PDF 10): the agreement rate between `(P, m)` and `(P', m')`, the
probability that independent draws from `P(m)` and `P'(m')` coincide, given by the inner product
`P(m) · P'(m') = ∑_a P(m)(a) P'(m')(a)`. -/
noncomputable def agreementRate (P : AlgorithmicPlayer M Act) (m : M)
    (P' : AlgorithmicPlayer M' Act) (m' : M') : ℝ :=
  ∑ a, P.dist m a * P'.dist m' a

/-- Definition 2: the self-agreement rate of `(P, m)`, the agreement rate of `(P, m)` with
`(P, m)`. -/
noncomputable def selfAgreementRate (P : AlgorithmicPlayer M Act) (m : M) : ℝ :=
  agreementRate P m P m

/-- A deterministic algorithm `f : M → Act` (Corollary 1, p. 9, PDF 10), deployed as the
algorithmic player whose output on input `m` is the point mass at `f m`. -/
noncomputable def ofDeterministic [DecidableEq Act] (f : M → Act) : AlgorithmicPlayer M Act where
  dist m a := if a = f m then 1 else 0
  dist_mem m := by
    refine ⟨fun a => ?_, ?_⟩
    · dsimp only; split_ifs <;> norm_num
    · simp

end AlgorithmicPlayer

end AlgoMonoculture



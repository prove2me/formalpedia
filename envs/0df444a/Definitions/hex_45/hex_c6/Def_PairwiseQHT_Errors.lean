-- Prove2me | Definitions.hex_45.hex_c6.Def_PairwiseQHT_Errors
-- name    : PairwiseQHT_Errors
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:26:08.972346+00:00
-- url     : https://prove2.me/theorems/45c6c9e7-3150-5bb4-9f9e-9310d27812ce
-- title:
--   POVM error, optimal ensemble and binary errors Err★, pretty good measurement and Err^pg, cutoff projectors (Eqs. (1)-(3), Proposition 5)
-- statement:
--   Let $H$ be a complex Hilbert space (any dimension) and $A=(A_i)_{i\in\iota}$ a finite family of bounded operators (an *ensemble*; the priors are absorbed, $A_i=p_i\rho_i$). $\operatorname{Tr}$ is the trace $\sum_e\langle e,Te\rangle$ over an orthonormal basis.
--
--   - A **POVM** is a family $(M_i)_{i\in\iota}$ with $M_i\ge0$ and $\sum_iM_i=\mathbb 1$.
--   - The **error** of $M$ on $A$ is $\sum_i\operatorname{Tr}A_i(\mathbb 1-M_i)$.
--   - The **optimal ensemble error** (Eq. (2)) is $\mathrm{Err}^\star(A_1,\dots,A_N)=\min_{\{M_i\}}\sum_i\operatorname{Tr}A_i(\mathbb 1-M_i)$ over POVMs.
--   - The **optimal binary error** (Eq. (1)) is $\mathrm{Err}^\star(X,Y)=\min_{0\le\Pi\le\mathbb 1}\operatorname{Tr}X(\mathbb 1-\Pi)+\operatorname{Tr}Y\Pi$, the case $N=2$; it keeps the priors (it is not a conditionally normalized error).
--   - The **pretty good measurement** of $A$: with $S=\sum_iA_i$, $M_i^{\mathrm{pg}}=S^{-1/2}A_iS^{-1/2}$, where $S^{-1/2}$ is the inverse square root of $S$ restricted to its support; $\sum_iM_i^{\mathrm{pg}}=\mathbb 1$ on $\operatorname{supp}S$. The **PGM error** (Eq. (3)) is $\mathrm{Err}^{\mathrm{pg}}(A_1,\dots,A_N)=\sum_i\operatorname{Tr}A_i(\mathbb 1-M_i^{\mathrm{pg}})$.
--   - For an orthonormal basis $(|k\rangle)_{k\ge0}$, the **cutoff projector** is $\Pi^m=\sum_{k=0}^m|k\rangle\langle k|$ (Proposition 5).
--
--   **Formalization Note** `tr` is the published `basisOperatorTrace` (meaningful on trace-class operators; positivity and trace class of the $A_i$ are hypotheses of the theorems). Errors are real parts of traces (the traces are real). `errOpt` is an infimum over the subtype of POVMs; for positive trace-class $A_i$ the values are $\ge0$, so the infimum is the paper's minimum. `errBin X Y = errOpt ![X, Y]`. Because $S^{-1/2}$ is unbounded in infinite dimension, `pgm A i` is the unique bounded self-adjoint $M$ with $S^{1/2}MS^{1/2}=A_i$ and $M=0$ on $\ker S$ (`IsPGMElement`; it exists for $0\le A_i\le S$ by Douglas factorization), with fallback $0$ never reached for positive ensembles. $S^{1/2}$ is `CFC.sqrt`. `cutoffProj b m` is $\sum_{k=0}^m\langle b_k,\cdot\rangle b_k$.
-- source:
--   Kuan-Yi Lee, Ludovico Lami, Sharp pairwise reduction for quantum hypothesis testing, arXiv:2609.28440v1, Eqs. (1)-(3) p. 2, Proposition 5 p. 5

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02

open QAlgorithms.Papers.Independent.Next46.P02
open scoped ComplexOrder

/-!
Lee–Lami, *Sharp pairwise reduction for quantum hypothesis testing*, arXiv:2609.28440v1, p. 2
(Eqs. (1)-(3)) and p. 5 (Proposition 5): the error of a measurement, the optimal ensemble
error `Err★`, the optimal binary error, the pretty good measurement and its error `Err^pg`, and
the finite-cutoff projectors `Π^m`.

All operators are bounded operators on a complex Hilbert space `H` of any dimension. An
ensemble is a finite family `A : ι → H →L[ℂ] H` of positive trace-class operators with the
priors absorbed (`A i = p_i ρ_i`); positivity and the trace class are hypotheses of the
theorems, not part of these definitions. `tr` is the basis-sum trace `basisOperatorTrace` of the
published module `QAlgorithms_Papers_Independent_Next46_P02`; it is meaningful on trace-class
operators, and every trace below is of a trace-class operator times a bounded one.
-/

noncomputable section

namespace PairwiseQHT

attribute [local instance] Classical.propDecidable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The trace `Tr T = Σ_k ⟨e_k, T e_k⟩` over the reference orthonormal basis (published
`basisOperatorTrace`); used only on trace-class operators. -/
def tr (T : H →L[ℂ] H) : ℂ := basisOperatorTrace T

/-- A POVM with outcomes `ι` (p. 2, after Eq. (2)): `M i ≥ 0` and `Σ_i M i = 1`. -/
def IsPOVM {ι : Type*} [Fintype ι] (M : ι → H →L[ℂ] H) : Prop :=
  (∀ i, 0 ≤ M i) ∧ ∑ i, M i = 1

/-- The error `Σ_i Tr A_i (1 − M_i)` of the measurement `M` on the ensemble `A` (Eqs. (2), (3)).
The traces are real for positive `A_i` and `0 ≤ M_i ≤ 1`; the real part is taken. -/
def errOf {ι : Type*} [Fintype ι] (A M : ι → H →L[ℂ] H) : ℝ :=
  ∑ i, (tr (A i * (1 - M i))).re

/-- Eq. (2): the optimal ensemble error `Err★(A_1, …, A_N) = min_{M POVM} Σ_i Tr A_i (1 − M_i)`,
as an infimum over all POVMs (for positive trace-class `A_i` the set of values is nonempty when
`ι` is, and bounded below by `0`). -/
def errOpt {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H) : ℝ :=
  ⨅ M : {M : ι → H →L[ℂ] H // IsPOVM M}, errOf A M.1

/-- Eq. (1): the optimal binary error `Err★(X, Y) = min_{0 ≤ Π ≤ 1} Tr X(1 − Π) + Tr YΠ`,
the case `N = 2` of Eq. (2) (two-outcome POVM `{1 − Π, Π}`); priors are kept, not normalized. -/
def errBin (X Y : H →L[ℂ] H) : ℝ := errOpt ![X, Y]

/-- `M` is the PGM element `S^{-1/2} A S^{-1/2}` of `A` relative to `S` (Eq. (3)), with
`S^{-1/2}` the inverse square root of `S` on its support: the bounded self-adjoint operator
vanishing on `ker S` with `S^{1/2} M S^{1/2} = A`. For `0 ≤ A ≤ S` it exists (Douglas
factorization) and is unique; in finite dimension it is the matrix `S^{-1/2} A S^{-1/2}`. -/
def IsPGMElement (S A M : H →L[ℂ] H) : Prop :=
  CFC.sqrt S * M * CFC.sqrt S = A ∧ IsSelfAdjoint M ∧ ∀ x, S x = 0 → M x = 0

/-- The pretty good measurement `M_i^pg = S^{-1/2} A_i S^{-1/2}`, `S = Σ_j A_j` (Eq. (3)).
The fallback `0` is never reached for a positive ensemble (where `0 ≤ A_i ≤ S`). -/
def pgm {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H) (i : ι) : H →L[ℂ] H :=
  if h : ∃ M, IsPGMElement (∑ j, A j) (A i) M then Classical.choose h else 0

/-- Eq. (3): the PGM error `Err^pg(A_1, …, A_N) = Σ_i Tr A_i (1 − M_i^pg)`. -/
def errPGM {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H) : ℝ :=
  errOf A (pgm A)

/-- Proposition 5 (p. 5): the finite-cutoff projector `Π^m = Σ_{k=0}^m |k⟩⟨k|` for an
orthonormal basis `(|k⟩)_{k ∈ ℕ}`. -/
def cutoffProj (b : HilbertBasis ℕ ℂ H) (m : ℕ) : H →L[ℂ] H :=
  ∑ k ∈ Finset.range (m + 1), (innerSL ℂ (b k)).smulRight (b k)

end PairwiseQHT



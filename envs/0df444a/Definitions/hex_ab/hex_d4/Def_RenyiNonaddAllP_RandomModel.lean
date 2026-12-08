-- Prove2me | Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
-- name    : RenyiNonaddAllP_RandomModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:43.584995+00:00
-- url     : https://prove2.me/theorems/abd4ad2e-cdad-5352-9081-7992befac500
-- title:
--   Projection-induced channels $\Phi_P$ (16), (20), $T(H)$ (29), normalized Choi matrix (37), Haar-random projections and the Section-III model
-- statement:
--   Section II (p. 5, (16), Definition II.1; pp. 5-6), Section III (p. 7, (19), (20), (29)), Section IV ((37), p. 9).
--
--   - Orthogonal projections ($P^*=P=P^2$); $R^{-1/2}$ of a positive semidefinite matrix by spectral calculus, with eigenvalue $0$ sent to $0$.
--   - The **projection-induced channel** $\Phi_P(\rho)=\operatorname{Tr}_A[P(P_A^{-1/2}\rho^TP_A^{-1/2}\otimes I_B)]$, $P_A=\operatorname{Tr}_BP$.
--   - $T(H)=\operatorname{Tr}_B(P(I_A\otimes H))$; the normalized Choi matrix $J=(P_A^{-1/2}\otimes I_B)P(P_A^{-1/2}\otimes I_B)$; the blocks $X_{ij}\in M_A$ of $X=\sum_{i,j}X_{ij}\otimes|i\rangle\langle j|$.
--   - A **Haar-random projection of rank $d$**: a measurable random matrix whose law is that of $UP_0U^*$, $U$ Haar-distributed on the unitary group (published `haarU`), $P_0$ a fixed projection of rank $d$.
--   - A **sequence of Haar-random projections** $P_n$ of ranks $d_n$ on $\mathbb C^n\otimes\mathbb C^k$, $1\le d_n\le nk$, with $d_n/(kn)\to t$; the **Section-III model** adds that the $P_n$ are independent.
--
--   **Formalization Note** Matrices carry the Borel σ-algebra. $\Phi_P$ is defined for every $P$; it is the paper's channel whenever $P_A>0$, which holds almost surely for all large $n$ in the Section-III model (Lemma II.2). The index $n=0$ carries no condition.
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Section II-VI and Appendices A-C (see the module header)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic

/-!
# Projection-induced channels and Haar-random projections

arXiv:2607.15210v2, Section II (p. 5, (16), Definition II.1; pp. 5-6), Section III (p. 7, (19),
(20), (29)) and Section IV (p. 9, (37)).

* orthogonal projections; `R_A^{-1/2}` by spectral calculus;
* the projection-induced channel `Φ_P(X) = Tr_A[P (P_A^{-1/2} Xᵀ P_A^{-1/2} ⊗ I_B)]`, `P_A = Tr_B P`
  ((16), (20)), `Tr_A` being the published `QFairEx.ptraceLeft`;
* `T(H) = Tr_B(P (I_A ⊗ H))` (29), the normalized Choi matrix
  `J = (P_A^{-1/2} ⊗ I_B) P (P_A^{-1/2} ⊗ I_B)` (37) and its blocks `J_{ij}`;
* a Haar-random projection of rank `d` on `ℂⁿ ⊗ ℂᵏ`: a random matrix with the law of `U P₀ U*`,
  `U` Haar-distributed on `U(nk)` (published `QAdvFew.PoQOracle.Supplement.haarU`), `P₀` a fixed
  rank-`d` projection;
* the Section-III model: a sequence `P_n` of Haar-random projections of ranks `d_n` on
  `ℂⁿ ⊗ ℂᵏ` with `d_n/(kn) → t`, and its independence.
-/

noncomputable section

namespace RenyiNonaddAllP

open Matrix MeasureTheory Filter Topology
open scoped Kronecker ComplexOrder

/-- Borel σ-algebra on square complex matrices (entrywise topology), so that random matrices,
their laws and their independence make sense. -/
instance instMeasurableSpaceMatrix (m : Type*) [Fintype m] : MeasurableSpace (Matrix m m ℂ) :=
  borel _

instance instBorelSpaceMatrix (m : Type*) [Fintype m] : BorelSpace (Matrix m m ℂ) := ⟨rfl⟩

/-- `P` is an orthogonal projection: `P* = P` and `P² = P`. -/
def IsProj {m : Type*} [Fintype m] (P : Matrix m m ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

/-- `R^{-1/2}` of a positive semidefinite matrix by spectral calculus, with the eigenvalue `0`
sent to `0` (so it is the genuine inverse square root whenever `R > 0`). -/
def invSqrt {m : Type*} [Fintype m] [DecidableEq m] (R : Matrix m m ℂ) : Matrix m m ℂ :=
  SuperaddPerm.hermFun (fun x => (Real.sqrt x)⁻¹) R

/-- The projection-induced (generalized Choi) channel of `P` (arXiv:2607.15210v2, (16),
Definition II.1, p. 5; (20), p. 7):
`Φ_P(ρ) = Tr_A[P (P_A^{-1/2} ρᵀ P_A^{-1/2} ⊗ I_B)]`, `P_A = Tr_B P`. -/
def projChannel {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Matrix (A × B) (A × B) ℂ) (ρ : Matrix A A ℂ) : Matrix B B ℂ :=
  QFairEx.ptraceLeft (P * ((invSqrt (SuperaddPerm.ptrace2 P) * ρᵀ * invSqrt (SuperaddPerm.ptrace2 P)) ⊗ₖ
    (1 : Matrix B B ℂ)))

/-- `T(H) = Tr_B(P (I_A ⊗ H))` (29), so that `T(I) = P_A`. -/
def Tmap {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (P : Matrix (A × B) (A × B) ℂ) (H : Matrix B B ℂ) : Matrix A A ℂ :=
  SuperaddPerm.ptrace2 (P * ((1 : Matrix A A ℂ) ⊗ₖ H))

/-- The normalized Choi matrix `J = (P_A^{-1/2} ⊗ I_B) P (P_A^{-1/2} ⊗ I_B)` ((7), (37)). -/
def normChoi {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  (invSqrt (SuperaddPerm.ptrace2 P) ⊗ₖ (1 : Matrix B B ℂ)) * P *
    (invSqrt (SuperaddPerm.ptrace2 P) ⊗ₖ (1 : Matrix B B ℂ))

/-- The block `X_{ij} ∈ M_A` of `X = Σ_{i,j} X_{ij} ⊗ |i⟩⟨j|` (Lemma II.3, p. 6; (37), p. 9):
`(X_{ij})_{ab} = X_{(a,i),(b,j)}`. -/
def block {A B : Type*} (X : Matrix (A × B) (A × B) ℂ) (i j : B) : Matrix A A ℂ :=
  fun a b => X (a, i) (b, j)

/-- `P : Ω → M_m` is a Haar-random projection of rank `d` under `μ` (pp. 5-6): `P` is measurable
and its law is the law of `U P₀ U*` for `U` Haar-distributed on the unitary group `U(m)` and
`P₀` a fixed projection of rank `d` (the law does not depend on the choice of `P₀`). -/
def IsHaarProjection {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (d : ℕ) {m : Type}
    [Fintype m] [DecidableEq m] (P : Ω → Matrix m m ℂ) : Prop :=
  Measurable P ∧ ∃ P₀ : Matrix m m ℂ, IsProj P₀ ∧ P₀.rank = d ∧
    μ.map P = (QAdvFew.PoQOracle.Supplement.haarU m).map
      (fun U : Matrix.unitaryGroup m ℂ => (U : Matrix m m ℂ) * P₀ * star (U : Matrix m m ℂ))

/-- A sequence of Haar-random projections `P_n` of ranks `d_n` on `ℂⁿ ⊗ ℂᵏ`, `1 ≤ d_n ≤ nk`,
with `d_n/(kn) → t` (Lemma II.3, p. 6; (19), p. 7). The index `n = 0` (the zero space) carries
no condition. No joint law is imposed here; see `HaarProjSeq.Indep`. -/
structure HaarProjSeq (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (k : ℕ) (t : ℝ) where
  /-- the ranks `d_n` -/
  d : ℕ → ℕ
  /-- the random projections `P_n : Ω → M_{nk}`, indexed by `ℂⁿ ⊗ ℂᵏ` -/
  P : (n : ℕ) → Ω → Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ
  rank_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n * k
  haar : ∀ n, 1 ≤ n → IsHaarProjection μ (d n) (P n)
  ratio : Tendsto (fun n : ℕ => (d n : ℝ) / ((k : ℝ) * n)) atTop (𝓝 t)

/-- The Section-III model (p. 7): the projections `P_n` are independent. -/
def HaarProjSeq.Indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ} {t : ℝ}
    (M : HaarProjSeq Ω μ k t) : Prop :=
  ProbabilityTheory.iIndepFun M.P μ

end RenyiNonaddAllP



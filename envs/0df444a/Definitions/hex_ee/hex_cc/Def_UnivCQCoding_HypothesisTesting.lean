-- Prove2me | Definitions.hex_ee.hex_cc.Def_UnivCQCoding_HypothesisTesting
-- name    : UnivCQCoding_HypothesisTesting
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:03.313477+00:00
-- url     : https://prove2.me/theorems/eecc2bcb-dbba-544b-9ba6-9b01edb3d171
-- title:
--   Spectral pinching and the optimal type-I errors $\alpha_\mu$, $\alpha^U_\mu$
-- statement:
--   * The pinching by a Hermitian $\sigma$ is $\mathcal P_\sigma(X)=\sum_\lambda E_\lambda XE_\lambda$, the sum over the distinct eigenvalues $\lambda$ of $\sigma$ with spectral projections $E_\lambda$.
--   * (B2): $\alpha_\mu(\rho\|\sigma)=\min\{\operatorname{Tr}\rho(I-M):0\le M\le I,\ \operatorname{Tr}\sigma M\le\mu\}$, the minimal type-I error at type-II level $\mu$.
--   * (B3): $\alpha^U_\mu(\rho\|\sigma)$ is the same minimum over tests on $(\mathbb C^d)^{\otimes n}$ with $[M,U^{\otimes n}]=0$ for every unitary $U$ on $\mathbb C^d$.
--
--   **Formalization Note** The paper uses the pinching without defining it (p. 27 calls it the spectral pinching); this is the standard definition, the projections obtained by functional calculus of the indicator of $\{\lambda\}$. The minima are written as infima over the feasible tests (the minimum is attained since the feasible set is compact); the feasible set contains $M=0$ for $\mu\ge0$ and the objective is nonnegative for positive semidefinite $\rho$, so the real infimum is the true one. The formula (B2) is used for every $\mu>0$; for $\mu\ge1$ its value is $0$ ($M=I$). (B2) writes "for states $\rho,\tau$", read as $\rho,\sigma$.
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, (B2)-(B3), p. 11; pinching used on pp. 12-13 and p. 27

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-!
# Pinching and the optimal type-I errors `α_μ`, `α^U_μ`

arXiv:2610.01941v1, Appendix B.1, p. 11, (B2)-(B3); the pinching `𝒫_σ` is used in Lemma S.2,
Proposition S.3 and Lemma S.4 (pp. 12-13) and called the "spectral pinching" on p. 27.

* `𝒫_σ(X) = ∑_λ E_λ X E_λ`, the sum over the distinct eigenvalues `λ` of the Hermitian matrix
  `σ`, with `E_λ` the spectral projection of `σ` onto the eigenvalue `λ` (the standard
  definition; the paper uses the pinching without defining it).
* `α_μ(ρ‖σ) = min {Tr ρ(I − M) : 0 ≤ M ≤ I, Tr σM ≤ μ}` (B2): the minimal type-I error when the
  type-II error is at most `μ`. Written as an infimum (the minimum is attained: the feasible set
  is compact). The feasible set always contains `M = 0` (for `μ ≥ 0`) and the objective is
  `≥ 0` for positive semidefinite `ρ`, so the real infimum is the true one. The formula is used
  for every `μ > 0` (for `μ ≥ 1`, `M = I` is feasible and the value is `0`).
* `α^U_μ(ρ‖σ)` (B3): the same minimum over tests on `(ℂ^d)^{⊗n}` that also commute with
  `U^{⊗n}` for every unitary `U` on `ℂ^d`.
-/

/-- The spectral projection of a matrix `σ` onto the eigenvalue `λ`: functional calculus of the
indicator of `{λ}` (on the finite spectrum every function is continuous). -/
noncomputable def specProj {H : Type*} [Fintype H] [DecidableEq H] (σ : Matrix H H ℂ) (ev : ℝ) :
    Matrix H H ℂ :=
  cfc (fun x : ℝ => if x = ev then (1 : ℝ) else 0) σ

/-- The pinching map `𝒫_σ(X) = ∑_λ E_λ X E_λ` over the distinct eigenvalues `λ` of a Hermitian
`σ` (the identity map if `σ` is not Hermitian; never used there). -/
noncomputable def pinch {H : Type*} [Fintype H] [DecidableEq H] (σ X : Matrix H H ℂ) :
    Matrix H H ℂ :=
  if h : σ.IsHermitian then
    ∑ ev ∈ Finset.univ.image h.eigenvalues, specProj σ ev * X * specProj σ ev
  else X

/-- A test: `0 ≤ M ≤ I`. -/
def IsTest {H : Type*} [Fintype H] [DecidableEq H] (M : Matrix H H ℂ) : Prop :=
  M.PosSemidef ∧ (1 - M).PosSemidef

/-- `α_μ(ρ‖σ) = inf {Tr ρ(I − M) : 0 ≤ M ≤ I, Tr σM ≤ μ}` (B2). -/
noncomputable def alphaMu {H : Type*} [Fintype H] [DecidableEq H] (μ : ℝ)
    (ρ σ : Matrix H H ℂ) : ℝ :=
  ⨅ M : {M : Matrix H H ℂ // IsTest M ∧ retr (σ * M) ≤ μ}, retr (ρ * (1 - M.1))

/-- `α^U_μ(ρ‖σ)` (B3): as `α_μ`, over tests `M` on `(ℂ^H)^{⊗n}` with `[M, U^{⊗n}] = 0` for every
unitary `U` on `ℂ^H`. -/
noncomputable def alphaMuU {H : Type*} [Fintype H] [DecidableEq H] {n : ℕ} (μ : ℝ)
    (ρ σ : Matrix (Fin n → H) (Fin n → H) ℂ) : ℝ :=
  ⨅ M : {M : Matrix (Fin n → H) (Fin n → H) ℂ //
      IsTest M ∧ retr (σ * M) ≤ μ ∧
        ∀ U ∈ unitary (Matrix H H ℂ), M * tensorPow U n = tensorPow U n * M},
    retr (ρ * (1 - M.1))

end UnivCQCoding



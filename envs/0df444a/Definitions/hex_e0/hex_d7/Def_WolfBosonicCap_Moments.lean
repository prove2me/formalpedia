-- Prove2me | Definitions.hex_e0.hex_d7.Def_WolfBosonicCap_Moments
-- name    : WolfBosonicCap_Moments
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:08.096979+00:00
-- url     : https://prove2.me/theorems/e0d76dde-51a5-5280-a46e-d2c83e9c03f8
-- title:
--   First moments, covariance matrix, Gaussian states, $\mathcal G(\rho)$ and valid covariance matrices
-- statement:
--   Let $\rho$ be a state of the modes $M$.
--
--   1. **Finite second moments.** $\rho$ has finite second moments if $\chi_\rho$ is twice continuously differentiable. Along each line, $t\mapsto\chi_\rho(t\xi)$ is the characteristic function of the distribution of $\xi\cdot R$ in $\rho$, so this holds exactly when every $\operatorname{tr}[\rho R_k^2]$ is finite.
--   2. **Moments.** The first moments are $d_k=\operatorname{tr}[\rho R_k]=-i\,\partial_k\chi_\rho(0)$. The covariance matrix, with the anticommutator convention (the vacuum has $\Gamma=\mathbb 1$), is
--   $$\Gamma_{kl}=\operatorname{tr}\big[\rho\{R_k-d_k,R_l-d_l\}_+\big]=-2\,\partial_k\partial_l\chi_\rho(0)-2d_kd_l .$$
--   3. **Gaussian states.** $\rho$ is Gaussian if it is a density operator with $\chi_\rho(\xi)=\exp(i\xi\cdot d-\frac14\xi\cdot\Gamma\xi)$ for some $d$ and $\Gamma$ (Eq. (1)).
--   4. **The Gaussian state with given moments.** $\rho_G(d,\Gamma)$ is the density operator with this characteristic function. It exists exactly when $\Gamma$ is a covariance matrix and is unique because $\chi$ determines the operator. $\mathcal G(\rho)=\rho_G(d(\rho),\Gamma(\rho))$ is the Gaussian state with the same first and second moments as $\rho$.
--   5. **Valid covariance matrices.** These are the real matrices $\gamma$ with $\gamma+i\sigma\ge0$ as complex Hermitian matrices. The inequality forces $\gamma$ to be symmetric.
--
--   **Formalization Note** The derivatives are Fréchet derivatives of $\chi_\rho$ on $\mathbb R^{2N}$. `gaussState d Γ` is a choice and is $0$ when no such state exists; every use in this mission has a valid covariance matrix.
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, Preliminaries, p. 1 (Eq. (1), first moments and CM); p. 2 (G(ρ_T)); p. 3 (Gaussian input states)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_43.hex_5e.Def_WolfBosonicCap_PhaseSpace

/-!
# First moments, covariance matrices, Gaussian states and the Gaussian state `G(ρ)`

Wolf, Pérez-García, Giedke, *Quantum Capacities of Bosonic Channels*, arXiv:quant-ph/0606132v1,
Preliminaries, p. 1, Eq. (1); `G(ρ)` on p. 2 (Eq. (6) and Fig. 1).

* `HasFiniteSecondMoments ρ`: the characteristic function `χ_ρ` is twice continuously
  differentiable. Along every line, `t ↦ χ_ρ(tξ)` is the characteristic function of the
  distribution of `ξ·R` in `ρ`, so this is exactly the condition that all second moments
  `tr[ρ R_k R_l]` are finite.
* `firstMoments ρ = d`, `d_k = tr[ρR_k] = −i ∂_kχ_ρ(0)`.
* `covMat ρ = Γ`, `Γ_kl = tr[ρ{R_k − d_k, R_l − d_l}_+] = −2 ∂_k∂_lχ_ρ(0) − 2 d_k d_l`
  (anticommutator convention: the vacuum has `Γ = 𝟙`).
* `IsGaussianState ρ`: a density operator whose characteristic function has the form (1).
* `gaussState d Γ`: the density operator with `χ = exp(iξ·d − ¼ξ·Γξ)` (it exists exactly when `Γ`
  is a valid covariance matrix, and is unique since `χ` determines the operator; `0` otherwise).
* `gaussify ρ = G(ρ)`: the Gaussian state with the first moments and covariance matrix of `ρ`.
* `validCM M`: real matrices `γ` with `γ + iσ ≥ 0` (Hermitian positive semidefinite; this forces
  `γ` symmetric), the covariance matrices of states.
-/

noncomputable section

open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity)

namespace WolfBosonicCap

attribute [local instance] Classical.propDecidable

variable {M : Type} [Fintype M]

/-- `ρ` has finite second moments: `χ_ρ` is `C²` (equivalently `tr[ρ R_k²] < ∞` for every `k`). -/
def HasFiniteSecondMoments (ρ : Op M) : Prop := ContDiff ℝ 2 (charFun ρ)

/-- First moments `d_k = tr[ρ R_k] = −i ∂_k χ_ρ(0)`. -/
def firstMoments (ρ : Op M) : Phase M → ℝ :=
  fun k => (-Complex.I * fderiv ℝ (charFun ρ) 0 (Pi.single k 1)).re

/-- Covariance matrix `Γ_kl = tr[ρ{R_k − d_k, R_l − d_l}_+] = −2 ∂_k∂_l χ_ρ(0) − 2 d_k d_l`. -/
def covMat (ρ : Op M) : Matrix (Phase M) (Phase M) ℝ :=
  fun k l => (-2 * fderiv ℝ (fun ξ => fderiv ℝ (charFun ρ) ξ (Pi.single l 1)) 0
      (Pi.single k 1)).re - 2 * firstMoments ρ k * firstMoments ρ l

/-- `ρ` is a Gaussian state: a density operator with `χ_ρ(ξ) = exp(iξ·d − ¼ ξ·Γξ)` (Eq. (1)). -/
def IsGaussianState (ρ : Op M) : Prop :=
  IsDensity ρ ∧ ∃ (d : Phase M → ℝ) (Γ : Matrix (Phase M) (Phase M) ℝ),
    ∀ ξ, charFun ρ ξ = gaussChar d Γ ξ

/-- The Gaussian state with first moments `d` and covariance matrix `Γ` (unique when it exists;
`0` if `Γ` is not a covariance matrix). -/
def gaussState (d : Phase M → ℝ) (Γ : Matrix (Phase M) (Phase M) ℝ) : Op M :=
  if h : ∃ ρ : Op M, IsDensity ρ ∧ ∀ ξ, charFun ρ ξ = gaussChar d Γ ξ then h.choose else 0

/-- `G(ρ)`: the Gaussian state with the same first moments and covariance matrix as `ρ`. -/
def gaussify (ρ : Op M) : Op M := gaussState (firstMoments ρ) (covMat ρ)

/-- Valid covariance matrices: `γ + iσ ≥ 0` as a complex Hermitian matrix. -/
def validCM (M : Type) [Fintype M] : Set (Matrix (Phase M) (Phase M) ℝ) :=
  {γ | (γ.map Complex.ofReal + Complex.I • (symplecticForm M).map Complex.ofReal).PosSemidef}

end WolfBosonicCap



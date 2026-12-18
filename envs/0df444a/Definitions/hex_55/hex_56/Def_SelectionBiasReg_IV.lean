-- Prove2me | Definitions.hex_55.hex_56.Def_SelectionBiasReg_IV
-- name    : SelectionBiasReg_IV
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:35.077511+00:00
-- url     : https://prove2.me/theorems/55569529-35ae-53ea-a52b-a429ad6070c3
-- title:
--   Linear IV restrictions (Assumption 3), $L_{IV}$, $C_{\eta,M}$ and the rate $R_{IV}$
-- statement:
--   For an ordered pair $\theta,\theta'$ with $X\sim D$: (index) $\mu_\pi=\langle\beta,x\rangle+\lambda_\pi(p_\pi)$ and $\mu_{\pi'}=\langle\beta',x\rangle+\lambda_{\pi'}(p_{\pi'})$ a.e.; (overlap) $p_\pi,p_{\pi'}\ge\eta$ a.e.; (moment) $\iint y^2k_\pi\,dy\,dD\le M$ and $\iint y^2k_{\pi'}\,dy\,dD\le M$; (rank) $\lambda_{\min}(\mathrm{Cov}(X\mid P_\pi=u,P_{\pi'}=v))\ge\rho$ for a.e. $(u,v)$; (anti-concentration) $E[|a^\top(X_1-X_2)|\mid u,v]\ge c_{iv}\|a\|_2\sqrt{\lambda_{\min}(\Sigma(u,v))}$. $L_{IV}=\sup_{D\in D_{IV}}E\|X\|_2$, $C_{\eta,M}=\sqrt{2M}/\eta+\sqrt M/\eta^2$ and $R_{IV}(\varepsilon)=c_{iv}^2\rho\varepsilon^2/(4L_{IV}^2C_{\eta,M}^2)$.
--
--   **Formalization Note.** The conditional law is Mathlib's `condDistrib`; every statement about it holds for almost every $(u,v)$, so it does not depend on the version. $\lambda_{\min}$ is the minimum of the Rayleigh quotient.
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Section 5.6, Assumption 3 and Theorem 5.14, pp. 38–40

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-! # Linear instrumental-variable restrictions (Assumption 3) and the rate `R_IV`

Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Section 5.6, Assumption 3 and
Theorem 5.14 (pp. 38–40). -/

variable {d : ℕ}

/-- The smallest eigenvalue of a symmetric matrix, as the minimum of the Rayleigh quotient
`λ_min(A) = inf_{‖u‖₂ = 1} u⊤ A u`.

**Formalization Note.** For symmetric `A` (covariance matrices, `E[XX⊤]`) this is the smallest
eigenvalue (Courant–Fischer); the infimum is over the nonempty compact unit sphere when `d ≥ 1`. -/
noncomputable def lamMin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨅ u : {u : Rd n // ‖u‖ = 1}, ∑ i, ∑ j, u.1 i * A i j * u.1 j

/-- The covariance matrix `Cov(X)` of a law `κ` on `ℝ^d`:
`Σ_{ij} = E[X_i X_j] − E[X_i] E[X_j]`. -/
noncomputable def covMatrix (κ : Measure (Rd d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (∫ x, x i * x j ∂κ) - (∫ x, x i ∂κ) * (∫ x, x j ∂κ)

/-- The pair of selection indices `(P_π, P_π′) = (p_π(X), p_π′(X))` (Assumption 3, item 4). -/
noncomputable def propPair (θ θ' : Tuple (Rd d)) (x : Rd d) : ℝ × ℝ :=
  (propensity θ x, propensity θ' x)

/-- A regular conditional law of `X` given `(P_π, P_π′) = (u, v)`, `X ∼ D` (Assumption 3, item 4).

**Formalization Note.** Mathlib's `condDistrib` (a Markov kernel disintegrating the joint law of
`(P_π, P_π′, X)`); every statement about it below holds for almost every `(u, v)`, so it does not
depend on the version. -/
noncomputable def ivCondLaw (θ θ' : Tuple (Rd d)) [IsFiniteMeasure θ.D] :
    Kernel (ℝ × ℝ) (Rd d) :=
  condDistrib id (propPair θ θ') θ.D

/-- **Assumption 3 (Instrumental Variable Restrictions)**, pp. 39–40, for the ordered pair
`θ = (f_β, s, D, Q)`, `θ′ = (f_β′, s′, D′, Q′)` with `X ∼ D` and constants `η ∈ (0, 1]`, `M < ∞`,
`ρ > 0`, `c_iv > 0`:
1. (index) there are `λ_π, λ_π′ : [η, 1] → ℝ` with `μ_π(x) = ⟨β, x⟩ + λ_π(p_π(x))` and
   `μ_π′(x) = ⟨β′, x⟩ + λ_π′(p_π′(x))` for `D`-a.e. `x`;
2. (overlap) `p_π(x) ≥ η` and `p_π′(x) ≥ η` for `D`-a.e. `x`;
3. (moment) `∫∫ y² k_π(x, y) dy dD(x) ≤ M` and `∫∫ y² k_π′(x, y) dy dD(x) ≤ M`;
4. (instrument rank) `λ_min(Cov(X | P_π = u, P_π′ = v)) ≥ ρ` for a.e. `(u, v)` in the support of
   `(P_π, P_π′)`;
5. (directional anti-concentration) for `X₁, X₂` independent draws from that conditional law, for
   every `a ∈ ℝ^d` and a.e. `(u, v)`, `E[|a⊤(X₁ − X₂)| | u, v] ≥ c_iv ‖a‖₂ √λ_min(Σ(u, v))`.

The uniform covariate moment bound `L_IV < ∞` of item 3 is `ivL D_IV ≠ ⊤` (see `ivL`).

**Formalization Note.** `λ_π, λ_π′` are functions on `ℝ` of which only the values on `[η, 1]`
enter (`η ≤ p ≤ 1` a.e.); the paper imposes no regularity on them. Item 4 records that the
conditional covariance exists (finite conditional second moment) for a.e. `(u, v)`. The moment
bounds and the conditional absolute moment are extended-nonnegative integrals. -/
structure IVAssumption3 (η M ρ civ : ℝ) (θ θ' : Tuple (Rd d)) [IsFiniteMeasure θ.D] : Prop where
  index : ∃ lam lam' : ℝ → ℝ,
    (∀ᵐ x ∂θ.D, selectedMean θ x = θ.f x + lam (propensity θ x)) ∧
    (∀ᵐ x ∂θ.D, selectedMean θ' x = θ'.f x + lam' (propensity θ' x))
  overlap : (∀ᵐ x ∂θ.D, η ≤ propensity θ x) ∧ (∀ᵐ x ∂θ.D, η ≤ propensity θ' x)
  moment : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (y ^ 2 * obsKernel θ.f θ.s θ.q x y) ∂volume ∂θ.D ≤
      ENNReal.ofReal M) ∧
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (y ^ 2 * obsKernel θ'.f θ'.s θ'.q x y) ∂volume ∂θ.D ≤
      ENNReal.ofReal M)
  rank : ∀ᵐ uv ∂(θ.D.map (propPair θ θ')),
    (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(ivCondLaw θ θ' uv)) < ⊤ ∧
      ρ ≤ lamMin (covMatrix (ivCondLaw θ θ' uv))
  anticoncentration : ∀ a : Rd d, ∀ᵐ uv ∂(θ.D.map (propPair θ θ')),
    ENNReal.ofReal (civ * ‖a‖ * Real.sqrt (lamMin (covMatrix (ivCondLaw θ θ' uv)))) ≤
      ∫⁻ x₁, ∫⁻ x₂, ENNReal.ofReal |inner ℝ a (x₁ - x₂)| ∂(ivCondLaw θ θ' uv)
        ∂(ivCondLaw θ θ' uv)

/-- `L_IV := sup_{D ∈ D_IV} E_{X∼D} ‖X‖₂` (Assumption 3, item 3), in `ℝ≥0∞`; Assumption 3
requires it to be finite. -/
noncomputable def ivL (DIV : Set (Measure (Rd d))) : ENNReal :=
  ⨆ μ ∈ DIV, ∫⁻ x, ENNReal.ofReal ‖x‖ ∂μ

/-- `C_{η,M} := √(2M)/η + √M/η²` (Theorem 5.14, p. 40). -/
noncomputable def ivC (η M : ℝ) : ℝ :=
  Real.sqrt (2 * M) / η + Real.sqrt M / η ^ 2

/-- `R_IV(ε) := c_iv² ρ ε² / (4 L_IV² C_{η,M}²)` (Theorem 5.14, p. 40).

**Formalization Note.** Real division: at `L_IV = 0` or `C_{η,M} = 0` (that is `M = 0`) the value
is `0`; in those cases no two linear regressors are `ε`-separated for `ε > 0` (when `L_IV = 0`) or
the moment hypothesis cannot hold, so the theorem's claim is unaffected. -/
noncomputable def ivRate (civ ρ L η M : ℝ) (ε : ℝ) : ℝ :=
  civ ^ 2 * ρ * ε ^ 2 / (4 * L ^ 2 * ivC η M ^ 2)

end SelectionBiasReg



-- Prove2me | Definitions.hex_b7.hex_d4.Def_SelectionBiasReg_IPW
-- name    : SelectionBiasReg_IPW
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:57.386558+00:00
-- url     : https://prove2.me/theorems/b7d4fc0e-3f90-54ca-9f8a-a748875f29a2
-- title:
--   Appendix E: IPW least-squares model, Assumptions 4–6, estimator (26), sandwich covariance and misspecified target
-- statement:
--   Model (22): $Y=X^\top\beta^\star+\xi$ with $X\perp\xi$, $U\sim\mathrm{Unif}(0,1)$ independent and $D=1\{U\le s(X,Y)\}$. Assumption 4: $E\xi=0$ and $0<\mathrm{Var}\,\xi<\infty$. Assumption 5: $M=E[XX^\top]$ is positive definite. Assumption 6: $s\ge\alpha>0$. The estimator (26) is $\hat\beta=\hat M^{-1}\frac1n\sum_iD_ix_iy_i/s(x_i,y_i)$ with $\hat M=\frac1n\sum_iD_ix_ix_i^\top/s(x_i,y_i)$. Further objects: $B=E[\xi^2XX^\top/s]$, $\hat B_n$, $\hat\Sigma_n=\hat M_n^{-1}\hat B_n\hat M_n^{-1}$, the misspecified target $\beta_{\hat s}=A_{\hat s}^{-1}E[rXY]$ with $r=s/\hat s$, and the $\chi^2_d$ tail.
--
--   **Formalization Note.** The matrix inverse is Mathlib's, which is $0$ for a singular matrix. Under Assumptions 4–5, $\beta^\star$ is the minimizer (23).
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Appendix E, (22)–(26), Assumptions 4–9, pp. 62–71

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-! # Appendix E: inverse-probability-weighted least squares with known (or estimated) `s`

Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Appendix E (pp. 62–71): model (22),
Assumptions 4–9, the target (23), the score (25), the estimator (26), Definition 15, the
misspecified target `β_ŝ` (p. 67) and the plug-in covariance `Σ̂_n` (p. 71).

**Formalization Note.** The model is Definition 4 with `F = F_lin`: covariates `X ∼ D⋆` and noise
`ξ` independent, `Y = X⊤β⋆ + ξ` (22), `U ∼ Unif(0, 1)` independent of `(X, ξ)` and
`D = 1{U ≤ s(X, Y)}`, so `s(x, y) = Pr(D = 1 | X = x, Y = y)`. The parameter `β⋆` of (22) is the
paper's target (23): under Assumptions 4–5 it is the unique minimizer of `E[(Y − X⊤β)²/2]`. -/

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- One draw `(X, ξ, U)` of the Appendix E model: measurable, `X ⊥ ξ`, `U ⊥ (X, ξ)`,
`U ∼ Unif(0, 1)`. -/
structure IPWDraw (P : Measure Ω) (X : Ω → Rd d) (ξ U : Ω → ℝ) : Prop where
  measurable_X : Measurable X
  measurable_ξ : Measurable ξ
  measurable_U : Measurable U
  indep_X_ξ : IndepFun X ξ P
  indep_U : IndepFun (fun ω => (X ω, ξ ω)) U P
  law_U : P.map U = unifLaw

/-- The outcome `Y = X⊤β⋆ + ξ` of model (22). -/
noncomputable def ipwY (β : Rd d) (X : Ω → Rd d) (ξ : Ω → ℝ) (ω : Ω) : ℝ :=
  inner ℝ (X ω) β + ξ ω

open Classical in
/-- The selection indicator `D = 1{U ≤ s(X, Y)}` (Definition 4), as a real number in `{0, 1}`. -/
noncomputable def ipwD (s : Rd d → ℝ → ℝ) (β : Rd d) (X : Ω → Rd d) (ξ U : Ω → ℝ) (ω : Ω) : ℝ :=
  if U ω ≤ s (X ω) (ipwY β X ξ ω) then 1 else 0

/-- An i.i.d. sample `(X_i, ξ_i, U_i)_{i ∈ ℕ}` of the Appendix E model. -/
structure IPWSample (P : Measure Ω) (X : ℕ → Ω → Rd d) (ξ U : ℕ → Ω → ℝ) : Prop where
  draw : ∀ i, IPWDraw P (X i) (ξ i) (U i)
  indep : iIndepFun (fun i ω => (X i ω, ξ i ω, U i ω)) P
  ident : ∀ i, IdentDistrib (fun ω => (X i ω, ξ i ω, U i ω)) (fun ω => (X 0 ω, ξ 0 ω, U 0 ω)) P P

/-- **Assumption 4 (Noise constraints)**, p. 63: exogeneity `E[ξ | X = x] = 0` and finite variance
`Var ξ = σ² < ∞` for some `σ > 0`.

**Formalization Note.** With `X ⊥ ξ` (Definition 4) exogeneity is `E[ξ] = 0`; finite variance is
`ξ ∈ L²`, and `σ > 0` is `Var ξ > 0`. -/
def Assumption4 (P : Measure Ω) (ξ : Ω → ℝ) : Prop :=
  MemLp ξ 2 P ∧ ∫ ω, ξ ω ∂P = 0 ∧ 0 < variance ξ P

/-- The second-moment matrix `M = E[XX⊤]`. -/
noncomputable def secondMoment (P : Measure Ω) (X : Ω → Rd d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ ω, X ω i * X ω j ∂P

/-- **Assumption 5 (Non-degeneracy)**, p. 63: `M = E[XX⊤]` is (well-defined and) positive
definite.

**Formalization Note.** "Well-defined" is `E‖X‖² < ∞`, so that no entry of `M` is a Bochner
integral of a non-integrable function. -/
def Assumption5 (P : Measure Ω) (X : Ω → Rd d) : Prop :=
  Integrable (fun ω => ‖X ω‖ ^ 2) P ∧ (secondMoment P X).PosDef

/-- **Assumption 6 (Pointwise overlap)**, p. 63: `inf_{x,y} s(x, y) ≥ α` with `α > 0`. -/
def Assumption6 (s : Rd d → ℝ → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ x y, α ≤ s x y

/-- The IPW Gram matrix `M̂ = (1/n) Σ_i D_i/s(x_i, y_i) x_i x_i⊤` of a sample of size `n`
(equation (26), p. 64). -/
noncomputable def gramHat (s : Rd d → ℝ → ℝ) (n : ℕ) (x : Fin n → Rd d) (y dd : Fin n → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (n : ℝ)⁻¹ * ∑ k, dd k / s (x k) (y k) * x k i * x k j

/-- **Estimator (26)**, p. 64:
`β̂ = ((1/n) Σ_i D_i/s(x_i, y_i) x_i x_i⊤)⁻¹ ((1/n) Σ_i D_i/s(x_i, y_i) x_i y_i)`.

**Formalization Note.** The data are the covariates `x_i`, selection indicators `D_i` and the
outcomes `y_i`, which enter only through `D_i y_i` (observed outcomes). The matrix inverse is
Mathlib's, which is `0` for a singular matrix; the paper leaves `β̂` undefined there, and every
guarantee below concerns the high-probability event on which `M̂` is invertible. -/
noncomputable def betaHat (s : Rd d → ℝ → ℝ) (n : ℕ) (x : Fin n → Rd d) (y dd : Fin n → ℝ) :
    Rd d :=
  WithLp.toLp 2 (Matrix.mulVec (gramHat s n x y dd)⁻¹
    (fun i => (n : ℝ)⁻¹ * ∑ k, dd k / s (x k) (y k) * x k i * y k))

/-- `B̂_n = (1/n) Σ_i D_i/s(x_i, y_i)² x_i x_i⊤ ξ̂_i²` with `ξ̂_i = y_i − x_i⊤β̂` (p. 71). -/
noncomputable def meatHat (s : Rd d → ℝ → ℝ) (n : ℕ) (x : Fin n → Rd d) (y dd : Fin n → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (n : ℝ)⁻¹ * ∑ k, dd k / s (x k) (y k) ^ 2 * x k i * x k j *
    (y k - inner ℝ (x k) (betaHat s n x y dd)) ^ 2

/-- The plug-in sandwich covariance `Σ̂_n = M̂_n⁻¹ B̂_n M̂_n⁻¹` (p. 71). -/
noncomputable def sigmaHat (s : Rd d → ℝ → ℝ) (n : ℕ) (x : Fin n → Rd d) (y dd : Fin n → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (gramHat s n x y dd)⁻¹ * meatHat s n x y dd * (gramHat s n x y dd)⁻¹

/-- The first `n` observations `(x_i, y_i, D_i)_{i < n}` of a sample, at the outcome `ω`. -/
def sampleX (X : ℕ → Ω → Rd d) (n : ℕ) (ω : Ω) : Fin n → Rd d := fun k => X k ω

/-- The outcomes `y_i = x_i⊤β⋆ + ξ_i`, `i < n`. -/
noncomputable def sampleY (β : Rd d) (X : ℕ → Ω → Rd d) (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun k => ipwY β (X k) (ξ k) ω

/-- The selection indicators `D_i`, `i < n`. -/
noncomputable def sampleD (s : Rd d → ℝ → ℝ) (β : Rd d) (X : ℕ → Ω → Rd d) (ξ U : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun k => ipwD s β (X k) (ξ k) (U k) ω

/-- The estimator (26) computed from the first `n` observations. -/
noncomputable def betaHatN (s : Rd d → ℝ → ℝ) (β : Rd d) (X : ℕ → Ω → Rd d) (ξ U : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : Rd d :=
  betaHat s n (sampleX X n ω) (sampleY β X ξ n ω) (sampleD s β X ξ U n ω)

/-- The plug-in covariance `Σ̂_n` computed from the first `n` observations. -/
noncomputable def sigmaHatN (s : Rd d → ℝ → ℝ) (β : Rd d) (X : ℕ → Ω → Rd d) (ξ U : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  sigmaHat s n (sampleX X n ω) (sampleY β X ξ n ω) (sampleD s β X ξ U n ω)

/-- `B := E[(ξ²/s(X, Y)) XX⊤]` (Theorem E.7, p. 70). -/
noncomputable def meatB (P : Measure Ω) (s : Rd d → ℝ → ℝ) (β : Rd d) (X : Ω → Rd d)
    (ξ : Ω → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ ω, ξ ω ^ 2 / s (X ω) (ipwY β X ξ ω) * X ω i * X ω j ∂P

/-- The weight `r = s/ŝ` and the misspecified Gram matrix `A_ŝ := E[r(X, Y) XX⊤]` (p. 67). -/
noncomputable def gramMis (P : Measure Ω) (s sh : Rd d → ℝ → ℝ) (β : Rd d) (X : Ω → Rd d)
    (ξ : Ω → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    ∫ ω, s (X ω) (ipwY β X ξ ω) / sh (X ω) (ipwY β X ξ ω) * X ω i * X ω j ∂P

/-- The misspecified population target `β_ŝ := A_ŝ⁻¹ E[r(X, Y) X Y]` (p. 67). -/
noncomputable def betaMis (P : Measure Ω) (s sh : Rd d → ℝ → ℝ) (β : Rd d) (X : Ω → Rd d)
    (ξ : Ω → ℝ) : Rd d :=
  WithLp.toLp 2 (Matrix.mulVec (gramMis P s sh β X ξ)⁻¹
    (fun i => ∫ ω, s (X ω) (ipwY β X ξ ω) / sh (X ω) (ipwY β X ξ ω) * X ω i *
      ipwY β X ξ ω ∂P))

/-- The upper tail `Pr(χ²_d > c)` of the chi-squared law with `d` degrees of freedom, the law of
`‖Z‖₂²` for `Z` standard Gaussian on `ℝ^d`. -/
noncomputable def chiSqTail (d : ℕ) (c : ℝ) : ENNReal :=
  stdGaussian (Rd d) {z | c < ‖z‖ ^ 2}

end SelectionBiasReg



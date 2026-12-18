-- Prove2me | Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
-- name    : PlaceboDiscontinuity_Estimators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:03.125772+00:00
-- url     : https://prove2.me/theorems/34ce9079-4240-5e16-9ced-781e5e5c362a
-- title:
--   Local linear, local IV, PDD and bias-corrected estimators (Section 4.2, Appendices D, F)
-- statement:
--   Finite-sample estimators of Section 4 and Appendices D and F from observations $(D_i,Y_i,W_i,Z_i,A_i)$ with $W_i,Z_i\in\mathbb R^q$: kernel weights $\omega_{i,\pm}$, $\delta_{i,\pm}$, regressors $R_{i,1}$, $R_{i,2}$, the matrices $\hat\Gamma_{\pm,1},\hat\Gamma_{\pm,2},\hat\Psi_{\pm,1},\hat\Psi_{\pm,2}$, local linear coefficients $\hat\beta$, the local IV estimator $\hat\nu_\pm=(\hat\alpha_{\pm,0},\hat\alpha_{\pm,1},\hat\gamma_\pm)$, the PDD estimator (3), the RDD jumps $\hat\tau^y_{rdd}$, $\hat\tau^w_{rdd}$, the residuals $Y^\perp$, $W^\perp$, $n^{-1}Q_-$ and the residualized IV coefficient of Proposition 1, $\hat\Omega_\pm$, $\hat\Lambda_\pm$, $\hat\pi_\pm$, $\hat\kappa^{w_j}_\pm$, $\hat\eta_{\pm,IV}$, $\hat\eta_{\pm,w_j}$, $\hat e_{+,w}$ and the bias-corrected estimator (4)/(6). Matrix inverses are total (zero for a singular matrix).
-- source:
--   arXiv:2507.12693v2, Section 4.2 (pp. 21-22), equation (3), Appendix D (p. 48), Appendix F.1-F.3, equations (4)/(6) (pp. 58-64)

import Mathlib

set_option autoImplicit false

open Matrix

namespace PlaceboDiscontinuity

/-!
# Local linear, local IV and bias-corrected PDD estimators (Singh–Stewart,
arXiv:2507.12693v2, Section 4.2, p. 21-22; Proposition 1, p. 23; Appendix D.1-D.2, p. 48;
Appendix F.1-F.4, pp. 58-65)

**Formalization Note.** A sample is a sequence `x : ℕ → Obs q` of observations
`(D_i, (Y_i, W_i, Z_i, A_i))` of which the first `n` are used; `W_i, Z_i ∈ ℝ^q` (the exactly
identified case `dim z = dim w = q` of p. 20).  `Tuning` holds the kernel `K`, the cutoff `d*`, the
bandwidth `h = h_n` and the bias-correction bandwidth `b = b_n`.  Every estimator is the paper's
closed form (Appendix D.2: `(R₁ᵀK R₁)⁻¹R₁ᵀK W`, `Ψ̂⁻¹(…)`); matrix inverses are Mathlib's
`Matrix.inv` (the zero matrix for a singular argument), so the estimators are total, and they are
the unique solutions of the paper's first-order conditions whenever the matrices are invertible.
The factor `1/n` of the paper's averages is kept (it cancels in every ratio).
`Side.plus`/`Side.minus` select the weights `ω_{i,+} = h⁻¹ 1(D_i ≥ d*) K(|D_i − d*|/h)` and
`ω_{i,−} = h⁻¹ 1(D_i < d*) K(|D_i − d*|/h)` (and `δ_{i,±}` with `b`).  `R₁ = (1, (D − d*)/h)`,
`R₂ = (1, (D − d*)/b, ((D − d*)/b)²)`.  Stacked vectors `(R; Z)` are indexed by `Fin k ⊕ Fin q`. -/

/-- A real vector of dimension `q`. -/
abbrev Vec (q : ℕ) := Fin q → ℝ

/-- An observation `(D, (Y, W, Z, A))`. -/
abbrev Obs (q : ℕ) := ℝ × ℝ × Vec q × Vec q × ℝ

namespace Obs
variable {q : ℕ}
/-- running variable -/
def D (o : Obs q) : ℝ := o.1
/-- outcome -/
def Y (o : Obs q) : ℝ := o.2.1
/-- placebo outcome -/
def W (o : Obs q) : Vec q := o.2.2.1
/-- placebo treatment -/
def Z (o : Obs q) : Vec q := o.2.2.2.1
/-- treatment -/
def A (o : Obs q) : ℝ := o.2.2.2.2
end Obs

/-- The two sides of the cutoff. -/
inductive Side
  | plus
  | minus
  deriving DecidableEq

/-- Kernel, cutoff, bandwidth `h` and bias-correction bandwidth `b`. -/
structure Tuning where
  K : ℝ → ℝ
  dstar : ℝ
  h : ℝ
  b : ℝ

namespace Tuning

variable {q : ℕ} (T : Tuning)

/-- `1(D ≥ d*)` on the right, `1(D < d*)` on the left. -/
noncomputable def sideInd (s : Side) (d : ℝ) : ℝ :=
  match s with
  | Side.plus => if T.dstar ≤ d then 1 else 0
  | Side.minus => if d < T.dstar then 1 else 0

/-- The local kernel weight with bandwidth `bw`: `bw⁻¹ 1(side) K(|D − d*| / bw)`
(`ω_{i,±}` for `bw = h`, `δ_{i,±}` for `bw = b`). -/
noncomputable def wt (s : Side) (bw : ℝ) (o : Obs q) : ℝ :=
  bw⁻¹ * T.sideInd s o.D * T.K (|o.D - T.dstar| / bw)

/-- `R_{i,1} = (1, (D_i − d*)/h)`. -/
noncomputable def R1 (o : Obs q) : Fin 2 → ℝ := ![1, (o.D - T.dstar) / T.h]

/-- `R_{i,2} = (1, (D_i − d*)/b, ((D_i − d*)/b)²)`. -/
noncomputable def R2 (o : Obs q) : Fin 3 → ℝ :=
  ![1, (o.D - T.dstar) / T.b, ((o.D - T.dstar) / T.b) ^ 2]

/-- The sample average `n⁻¹ Σ_{i<n} f i`. -/
noncomputable def avg {V : Type*} [AddCommGroup V] [Module ℝ V] (n : ℕ) (f : ℕ → V) : V :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f i

/-- `Γ̂_{±,1} = n⁻¹ Σ ω_{i,±} R_{i,1} R_{i,1}ᵀ`. -/
noncomputable def GammaHat1 (s : Side) (x : ℕ → Obs q) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  avg n fun i => T.wt s T.h (x i) • vecMulVec (T.R1 (x i)) (T.R1 (x i))

/-- `Γ̂_{±,2} = n⁻¹ Σ δ_{i,±} R_{i,2} R_{i,2}ᵀ`. -/
noncomputable def GammaHat2 (s : Side) (x : ℕ → Obs q) (n : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  avg n fun i => T.wt s T.b (x i) • vecMulVec (T.R2 (x i)) (T.R2 (x i))

/-- `Ψ̂_{±,1} = n⁻¹ Σ ω_{i,±} (R_{i,1}; Z_i)(R_{i,1}ᵀ, W_iᵀ)`. -/
noncomputable def PsiHat1 (s : Side) (x : ℕ → Obs q) (n : ℕ) :
    Matrix (Fin 2 ⊕ Fin q) (Fin 2 ⊕ Fin q) ℝ :=
  avg n fun i => T.wt s T.h (x i) •
    vecMulVec (Sum.elim (T.R1 (x i)) (x i).Z) (Sum.elim (T.R1 (x i)) (x i).W)

/-- `Ψ̂_{±,2} = n⁻¹ Σ δ_{i,±} (R_{i,2}; Z_i)(R_{i,2}ᵀ, W_iᵀ)`. -/
noncomputable def PsiHat2 (s : Side) (x : ℕ → Obs q) (n : ℕ) :
    Matrix (Fin 3 ⊕ Fin q) (Fin 3 ⊕ Fin q) ℝ :=
  avg n fun i => T.wt s T.b (x i) •
    vecMulVec (Sum.elim (T.R2 (x i)) (x i).Z) (Sum.elim (T.R2 (x i)) (x i).W)

/-- The local linear coefficient `β̂ = Γ̂_{±,1}⁻¹ n⁻¹ Σ ω_{i,±} R_{i,1} r(x_i)` of a response `r`
(the minimiser of `n⁻¹ Σ ω_{i,±}(r_i − R_{i,1}ᵀβ)²`, Hahn et al.; p. 22-23, 48). -/
noncomputable def llCoef (s : Side) (x : ℕ → Obs q) (n : ℕ) (r : Obs q → ℝ) : Fin 2 → ℝ :=
  (T.GammaHat1 s x n)⁻¹ *ᵥ avg n fun i => (T.wt s T.h (x i) * r (x i)) • T.R1 (x i)

/-- `β̂_{±,0}` for the response `r` (first component). -/
noncomputable def betaHat0 (s : Side) (x : ℕ → Obs q) (n : ℕ) (r : Obs q → ℝ) : ℝ :=
  T.llCoef s x n r 0

/-- `β̂^w_{±,0} = (β̂^{w_1}_{±,0}, …, β̂^{w_q}_{±,0})`. -/
noncomputable def betaHatW0 (s : Side) (x : ℕ → Obs q) (n : ℕ) : Vec q :=
  fun j => T.betaHat0 s x n fun o => o.W j

/-- The local IV estimator `ν̂_± = Ψ̂_{±,1}⁻¹ n⁻¹ Σ ω_{i,±}(R_{i,1}; Z_i) Y_i` (pp. 21-22, 48). -/
noncomputable def nuHat (s : Side) (x : ℕ → Obs q) (n : ℕ) : Fin 2 ⊕ Fin q → ℝ :=
  (T.PsiHat1 s x n)⁻¹ *ᵥ avg n fun i =>
    (T.wt s T.h (x i) * (x i).Y) • Sum.elim (T.R1 (x i)) (x i).Z

/-- `α̂_{±,0}`. -/
noncomputable def alphaHat0 (s : Side) (x : ℕ → Obs q) (n : ℕ) : ℝ := T.nuHat s x n (Sum.inl 0)

/-- `γ̂_± ∈ ℝ^q`. -/
noncomputable def gammaHat (s : Side) (x : ℕ → Obs q) (n : ℕ) : Vec q :=
  fun j => T.nuHat s x n (Sum.inr j)

/-- The PDD estimator, equation (3) (p. 22):
`τ̂_pdd = α̂_{+,0} + (β̂^w_{+,0})ᵀγ̂_+ − (α̂_{−,0} + (β̂^w_{+,0})ᵀγ̂_−)`. -/
noncomputable def tauHatPdd (x : ℕ → Obs q) (n : ℕ) : ℝ :=
  T.alphaHat0 Side.plus x n + T.betaHatW0 Side.plus x n ⬝ᵥ T.gammaHat Side.plus x n -
    (T.alphaHat0 Side.minus x n + T.betaHatW0 Side.plus x n ⬝ᵥ T.gammaHat Side.minus x n)

/-- `τ̂^y_rdd = β̂^y_{+,0} − β̂^y_{−,0}`. -/
noncomputable def tauHatYRdd (x : ℕ → Obs q) (n : ℕ) : ℝ :=
  T.betaHat0 Side.plus x n Obs.Y - T.betaHat0 Side.minus x n Obs.Y

/-- `τ̂^w_rdd = β̂^w_{+,0} − β̂^w_{−,0} ∈ ℝ^q`. -/
noncomputable def tauHatWRdd (x : ℕ → Obs q) (n : ℕ) : Vec q :=
  T.betaHatW0 Side.plus x n - T.betaHatW0 Side.minus x n

/-- `Y^⊥_i`: residual of the below-cutoff local linear regression of `Y` on `(1, (D − d*)/h)`. -/
noncomputable def Yperp (x : ℕ → Obs q) (n : ℕ) (o : Obs q) : ℝ :=
  o.Y - T.R1 o ⬝ᵥ T.llCoef Side.minus x n Obs.Y

/-- `W^⊥_i`: the residuals of the below-cutoff local linear regressions of `W_{·,j}`. -/
noncomputable def Wperp (x : ℕ → Obs q) (n : ℕ) (o : Obs q) : Vec q :=
  fun j => o.W j - T.R1 o ⬝ᵥ T.llCoef Side.minus x n (fun o' => o'.W j)

/-- `n⁻¹ Q₋ = n⁻¹ Σ ω_{i,−} Z_i (W_i^⊥)ᵀ` (Appendix D-E, pp. 50-54:
`Q₋ = Zᵀ K₋ (I − R₁(R₁ᵀK₋R₁)⁻¹R₁ᵀK₋) W`). -/
noncomputable def QminusAvg (x : ℕ → Obs q) (n : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  avg n fun i => T.wt Side.minus T.h (x i) • vecMulVec (x i).Z (T.Wperp x n (x i))

/-- The residualized local IV coefficient of Proposition 1:
`[n⁻¹ Σ ω_{i,−} Z_i (W_i^⊥)ᵀ]⁻¹ n⁻¹ Σ ω_{i,−} Z_i Y_i^⊥`. -/
noncomputable def gammaTildeMinus (x : ℕ → Obs q) (n : ℕ) : Vec q :=
  (T.QminusAvg x n)⁻¹ *ᵥ avg n fun i =>
    (T.wt Side.minus T.h (x i) * T.Yperp x n (x i)) • (x i).Z

/-! ## Bias-correction objects (Appendix F.1, F.3, pp. 59-64) -/

/-- `Ω̂_± = n⁻¹ Σ ω_{i,±} (R_{i,1}; Z_i) ((D_i − d*)/h)²`. -/
noncomputable def OmegaHat (s : Side) (x : ℕ → Obs q) (n : ℕ) : Fin 2 ⊕ Fin q → ℝ :=
  avg n fun i => (T.wt s T.h (x i) * (((x i).D - T.dstar) / T.h) ^ 2) •
    Sum.elim (T.R1 (x i)) (x i).Z

/-- `Λ̂_± = n⁻¹ Σ ω_{i,±} R_{i,1} ((D_i − d*)/h)²`. -/
noncomputable def LambdaHat (s : Side) (x : ℕ → Obs q) (n : ℕ) : Fin 2 → ℝ :=
  avg n fun i => (T.wt s T.h (x i) * (((x i).D - T.dstar) / T.h) ^ 2) • T.R1 (x i)

/-- The local quadratic IV vector `Ψ̂_{±,2}⁻¹ n⁻¹ Σ δ_{i,±}(R_{i,2}; Z_i) Y_i`; its first three
components are `π̂_±` (p. 63). -/
noncomputable def piHatFull (s : Side) (x : ℕ → Obs q) (n : ℕ) : Fin 3 ⊕ Fin q → ℝ :=
  (T.PsiHat2 s x n)⁻¹ *ᵥ avg n fun i =>
    (T.wt s T.b (x i) * (x i).Y) • Sum.elim (T.R2 (x i)) (x i).Z

/-- `π̂_±` (the `R_{i,2}` block). -/
noncomputable def piHat (s : Side) (x : ℕ → Obs q) (n : ℕ) : Fin 3 → ℝ :=
  fun k => T.piHatFull s x n (Sum.inl k)

/-- `ĝ^{(2)}_±(0) = (2/b²) e₂ᵀπ̂_±`. -/
noncomputable def g2Hat (s : Side) (x : ℕ → Obs q) (n : ℕ) : ℝ := 2 / T.b ^ 2 * T.piHat s x n 2

/-- `η̂_{±,IV} = (h²/2) Ω̂_± ĝ^{(2)}_±(0)`. -/
noncomputable def etaHatIV (s : Side) (x : ℕ → Obs q) (n : ℕ) : Fin 2 ⊕ Fin q → ℝ :=
  (T.h ^ 2 / 2 * T.g2Hat s x n) • T.OmegaHat s x n

/-- `κ̂^{w_j}_± = Γ̂_{±,2}⁻¹ n⁻¹ Σ δ_{i,±} R_{i,2} W_{i,j}` (p. 63). -/
noncomputable def kappaHat (s : Side) (x : ℕ → Obs q) (n : ℕ) (j : Fin q) : Fin 3 → ℝ :=
  (T.GammaHat2 s x n)⁻¹ *ᵥ avg n fun i => (T.wt s T.b (x i) * (x i).W j) • T.R2 (x i)

/-- `μ̂^{(2)}_{±,w_j}(0) = (2/b²) e₂ᵀκ̂^{w_j}_±`. -/
noncomputable def mu2Hat (s : Side) (x : ℕ → Obs q) (n : ℕ) (j : Fin q) : ℝ :=
  2 / T.b ^ 2 * T.kappaHat s x n j 2

/-- `η̂_{±,w_j} = (h²/2) Λ̂_± μ̂^{(2)}_{±,w_j}(0)`. -/
noncomputable def etaHatW (s : Side) (x : ℕ → Obs q) (n : ℕ) (j : Fin q) : Fin 2 → ℝ :=
  (T.h ^ 2 / 2 * T.mu2Hat s x n j) • T.LambdaHat s x n

/-- `ê_{+,w} = (1, 0, (β̂^w_{+,0})ᵀ)ᵀ`. -/
noncomputable def eHatW (x : ℕ → Obs q) (n : ℕ) : Fin 2 ⊕ Fin q → ℝ :=
  Sum.elim ![1, 0] (T.betaHatW0 Side.plus x n)

/-- The bias-corrected estimator, equations (4)/(6) (pp. 29, 64):
`τ̂^rbc = τ̂_pdd − ( ê_{+,w}ᵀ(Ψ̂_{+,1}⁻¹η̂_{+,IV} − Ψ̂_{−,1}⁻¹η̂_{−,IV})
  + Σ_j (γ̂_{+,j} − γ̂_{−,j}) e₀ᵀΓ̂_{+,1}⁻¹η̂_{+,w_j} )`. -/
noncomputable def tauHatRbc (x : ℕ → Obs q) (n : ℕ) : ℝ :=
  T.tauHatPdd x n -
    (T.eHatW x n ⬝ᵥ ((T.PsiHat1 Side.plus x n)⁻¹ *ᵥ T.etaHatIV Side.plus x n -
        (T.PsiHat1 Side.minus x n)⁻¹ *ᵥ T.etaHatIV Side.minus x n) +
      ∑ j : Fin q, (T.gammaHat Side.plus x n j - T.gammaHat Side.minus x n j) *
        ((T.GammaHat1 Side.plus x n)⁻¹ *ᵥ T.etaHatW Side.plus x n j) 0)

end Tuning

end PlaceboDiscontinuity



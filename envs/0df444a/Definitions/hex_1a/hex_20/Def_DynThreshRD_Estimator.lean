-- Prove2me | Definitions.hex_1a.hex_20.Def_DynThreshRD_Estimator
-- name    : DynThreshRD_Estimator
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:47.079824+00:00
-- url     : https://prove2.me/theorems/1a204dfa-57be-58c0-848e-a2cf3db60e15
-- title:
--   The twice-discounted local linear regression (10)-(11), its population version (B.12), the fixed-effects objects (C.1) and the unit-clustered sandwich variance estimator
-- statement:
--   n IID trajectories from P_{π_c}; the observed horizon T_n (T_n = T for finite T, T_n → ∞ for T = ∞); the discounted future sums Γ^R_{i,t} = ∑_{s=0}^{T_n - t} γ^s R_{i,t+s} (10); the weighted least-squares objective of (11) with weights γ^t K(|Z_{i,t} - c|/h), time fixed effects α_t and slopes β_0, β_1 on both sides; the estimator τ̂^R(h), the τ-coordinate of the least-norm minimizer, and τ̂_RD = τ̂^Y/τ̂^A; the population optimizer τ^R_n of (B.12); K_h, U_t(h), X_t(h) of (C.1), μ_t(h), X̄_t(h), the profiled matrices M_n and vectors v^R_n and their empirical analogues; ζ^R_n, α^R_{n,t} and the influence functions ψ^R_{n,i} of Lemma C.6; the centered regressors r(Z_{i,t}), the sandwich matrix, the residual-based ψ̂^R_{n,i}, V̂_{GH,n}, V̂_{RD,n}; and the standard normal quantile.
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Section 3, eqs. (10)-(11), pp. 7-8; (B.12), p. 32; Definition 1 (C.1), p. 37; Lemmas C.2 and C.6, pp. 39, 53; Proposition 6, p. 10

import Definitions.hex_a1.hex_86.Def_DynThreshRD_Model
import Definitions.hex_e1.hex_a2.Def_DynThreshRD_Asymptotics

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped ENNReal Topology

noncomputable section

namespace DynThreshRD

/-! # The twice-discounted local linear regression (10)-(11), arXiv:2512.15244v2, p. 8, its
population version (B.12), the fixed-effects representation (C.1) and the unit-clustered
sandwich estimator of Proposition 6 -/

/-- A sample of `n` trajectories. -/
abbrev Sample (n : ℕ) := Fin n → (ℕ → Obs)

/-- The law of `n` IID trajectories from `P_{π_c}` (Assumption 2). -/
def sampleLaw (M : Model) (c : ℝ) (n : ℕ) : Measure (Sample n) :=
  Measure.pi (fun _ : Fin n => law M c)

instance (M : Model) (c : ℝ) (n : ℕ) : IsProbabilityMeasure (sampleLaw M c n) := by
  unfold sampleLaw; infer_instance

/-- The observed horizon `T_n` (p. 7): `T_n = T` when `T < ∞`, and `T_n → ∞` when `T = ∞`. -/
def ObservedHorizon (T : ℕ∞) (Tn : ℕ → ℕ) : Prop :=
  (∀ k : ℕ, T = (k : ℕ∞) → ∀ n, Tn n = k) ∧ (T = ⊤ → Tendsto Tn atTop atTop)

/-- `Γ^R_t = ∑_{s=0}^{T_n - t} γ^s R_{t+s}` (10), observed up to the horizon `T_n`. -/
def Gam (γ : ℝ) (Tn : ℕ) (R : Resp) (ω : ℕ → Obs) (t : ℕ) : ℝ :=
  ∑ s ∈ range (Tn - t + 1), γ ^ s * R.at ω (t + s)

/-- `K(|z - c|/h)`, which is `0` at `z = -∞` (`K` is supported on `[-1, 1]`). -/
def kw (K : ℝ → ℝ) (h c : ℝ) (z : EReal) : ℝ :=
  if z = ⊥ then 0 else K (|z.toReal - c| / h)

/-- `1{z ≥ c}` for `z ∈ ℝ ∪ {-∞}`. -/
def indGe (c : ℝ) (z : EReal) : ℝ := if (c : EReal) ≤ z then 1 else 0

/-- `Z_t - c` (only used where the kernel weight is nonzero, hence `Z_t > -∞`). -/
def zc (c : ℝ) (ω : ℕ → Obs) (t : ℕ) : ℝ := (Zt ω t).toReal - c

/-- The parameter `(τ, (α_t)_{t ≤ T_n}, β_0, β_1)` of the regression (11). -/
abbrev LLRParam (m : ℕ) := ℝ × (Fin (m + 1) → ℝ) × ℝ × ℝ

/-- The squared Euclidean norm of a parameter. -/
def sqNorm {m : ℕ} (θ : LLRParam m) : ℝ :=
  θ.1 ^ 2 + ∑ t, θ.2.1 t ^ 2 + θ.2.2.1 ^ 2 + θ.2.2.2 ^ 2

/-- The residual `Γ^R_t - τ A_t - α_t - β_0 (Z_t - c) - β_1 A_t (Z_t - c)`. -/
def llrResid (γ c : ℝ) (Tn : ℕ) (R : Resp) (ω : ℕ → Obs) (t : Fin (Tn + 1))
    (θ : LLRParam Tn) : ℝ :=
  Gam γ Tn R ω t - θ.1 * At ω t - θ.2.1 t - θ.2.2.1 * zc c ω t - θ.2.2.2 * At ω t * zc c ω t

/-- The weighted least-squares objective of (11), weights `w_{i,t}(h) = γ^t K(|Z_{i,t}-c|/h)`. -/
def llrObj (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) (R : Resp) {n : ℕ} (D : Sample n)
    (θ : LLRParam Tn) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, ∑ t : Fin (Tn + 1),
    γ ^ (t : ℕ) * kw K h c (Zt (D i) t) * llrResid γ c Tn R (D i) t θ ^ 2

/-- The population objective of (B.12). -/
def popObj (M : Model) (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) (R : Resp) (θ : LLRParam Tn) : ℝ :=
  ∫ ω, ∑ t : Fin (Tn + 1),
    γ ^ (t : ℕ) * kw K h c (Zt ω t) * llrResid γ c Tn R ω t θ ^ 2 ∂(law M c)

/-- `θ` minimizes `F`. -/
def IsMinOf {P : Type*} (F : P → ℝ) (θ : P) : Prop := ∀ θ', F θ ≤ F θ'

/-- The minimizers of `F` of least squared norm (a singleton for a least-squares objective). -/
def minNormArgmin {m : ℕ} (F : LLRParam m → ℝ) : Set (LLRParam m) :=
  {θ | IsMinOf F θ ∧ ∀ θ', IsMinOf F θ' → sqNorm θ ≤ sqNorm θ'}

open Classical in
/-- The selected minimizer: the least-norm minimizer (`0` if there were none). -/
def selParam {m : ℕ} (S : Set (LLRParam m)) : LLRParam m :=
  if h : S.Nonempty then h.some else 0

/-- The empirical minimizer of (11) (least-norm selection). -/
def llrFit (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) (R : Resp) {n : ℕ} (D : Sample n) :
    LLRParam Tn :=
  selParam (minNormArgmin (llrObj γ c K h Tn R D))

/-- `τ̂^R(h) = e_1^T argmin (…)` of (11). -/
def tauHat (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) (R : Resp) {n : ℕ} (D : Sample n) : ℝ :=
  (llrFit γ c K h Tn R D).1

/-- `τ̂_RD = τ̂^Y(h) / τ̂^A(h)` (11). -/
def tauHatRD (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) {n : ℕ} (D : Sample n) : ℝ :=
  tauHat γ c K h Tn .Y D / tauHat γ c K h Tn .A D

/-- The population optimizer `τ^R_n = e_1^T argmin E_{π_c}[…]` of (B.12) (least-norm
selection). -/
def popTau (M : Model) (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) (R : Resp) : ℝ :=
  (selParam (minNormArgmin (popObj M γ c K h Tn R))).1

/-! ## Definition 1 (C.1) and the fixed-effects representation of Lemma C.2 -/

/-- `K_h(z) = K(|z - c|/h)/h` (C.1). -/
def Kh (K : ℝ → ℝ) (h c : ℝ) (z : EReal) : ℝ := kw K h c z / h

/-- `U_t(h) = (Z_t - c)/h` (C.1). -/
def Ut (h c : ℝ) (ω : ℕ → Obs) (t : ℕ) : ℝ := zc c ω t / h

/-- `X_t(h) = (A_t, U_t(h), A_t U_t(h))^T` (C.1). -/
def Xreg (h c : ℝ) (ω : ℕ → Obs) (t : ℕ) : Fin 3 → ℝ :=
  ![At ω t, Ut h c ω t, At ω t * Ut h c ω t]

/-- `μ_t(h) = E[K_h(Z_t) X_t(h)] / E[K_h(Z_t)]` (`0` when the denominator is `0`). -/
def muT (M : Model) (c : ℝ) (K : ℝ → ℝ) (h : ℝ) (t : ℕ) : Fin 3 → ℝ :=
  fun k => (∫ ω, Kh K h c (Zt ω t) * Xreg h c ω t k ∂(law M c)) /
    ∫ ω, Kh K h c (Zt ω t) ∂(law M c)

/-- `M_n = ∑_{t=0}^{T_n} γ^t E[K_h(Z_t) {X_t(h) - μ_t(h)}^{⊗2}]`. -/
def Mpop (M : Model) (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun k l => ∑ t ∈ range (Tn + 1), γ ^ t * ∫ ω, Kh K h c (Zt ω t) *
    (Xreg h c ω t k - muT M c K h t k) * (Xreg h c ω t l - muT M c K h t l) ∂(law M c)

/-- `v^R_n = ∑_{t=0}^{T_n} γ^t E[K_h(Z_t) {X_t(h) - μ_t(h)} Γ^R_t]`. -/
def vpop (M : Model) (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) (R : Resp) : Fin 3 → ℝ :=
  fun k => ∑ t ∈ range (Tn + 1), γ ^ t * ∫ ω, Kh K h c (Zt ω t) *
    (Xreg h c ω t k - muT M c K h t k) * Gam γ Tn R ω t ∂(law M c)

/-- `X̄_t(h) = (n^{-1} ∑_i K_h(Z_{i,t}) X_{i,t}(h)) / (n^{-1} ∑_i K_h(Z_{i,t}))` (`0` when the
denominator is `0`). -/
def Xbar (c : ℝ) (K : ℝ → ℝ) (h : ℝ) {n : ℕ} (D : Sample n) (t : ℕ) : Fin 3 → ℝ :=
  fun k => ((1 / (n : ℝ)) * ∑ i, Kh K h c (Zt (D i) t) * Xreg h c (D i) t k) /
    ((1 / (n : ℝ)) * ∑ i, Kh K h c (Zt (D i) t))

/-- `(1/n) ∑_i ∑_{t=0}^{T_n} γ^t K_h(Z_{i,t}) {X_{i,t}(h) - X̄_t(h)}^{⊗2}`. -/
def Memp (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) {n : ℕ} (D : Sample n) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun k l => (1 / (n : ℝ)) * ∑ i, ∑ t ∈ range (Tn + 1), γ ^ t * Kh K h c (Zt (D i) t) *
    (Xreg h c (D i) t k - Xbar c K h D t k) * (Xreg h c (D i) t l - Xbar c K h D t l)

/-- `(1/n) ∑_i ∑_{t=0}^{T_n} γ^t K_h(Z_{i,t}) {X_{i,t}(h) - X̄_t(h)} Γ^R_{i,t}`. -/
def vemp (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) (R : Resp) {n : ℕ} (D : Sample n) : Fin 3 → ℝ :=
  fun k => (1 / (n : ℝ)) * ∑ i, ∑ t ∈ range (Tn + 1), γ ^ t * Kh K h c (Zt (D i) t) *
    (Xreg h c (D i) t k - Xbar c K h D t k) * Gam γ Tn R (D i) t

/-! ## The influence functions of Lemma C.6 -/

/-- `ζ^R_n = M_n^{-1} v^R_n`. -/
def zetaN (M : Model) (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) (R : Resp) : Fin 3 → ℝ :=
  (Mpop M γ c K h Tn)⁻¹ *ᵥ vpop M γ c K h Tn R

/-- `α^R_{n,t} = E[K_h(Z_t){Γ^R_t - (ζ^R_n)^T X_t(h)}] / E[K_h(Z_t)]` (`0` when the denominator is
`0`). -/
def alphaN (M : Model) (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) (R : Resp) (t : ℕ) : ℝ :=
  (∫ ω, Kh K h c (Zt ω t) * (Gam γ Tn R ω t - dotProduct (zetaN M γ c K h Tn R) (Xreg h c ω t))
      ∂(law M c)) / ∫ ω, Kh K h c (Zt ω t) ∂(law M c)

/-- `ψ^R_{n,i} = √h e_1^T M_n^{-1} ∑_{t=0}^{T_n} γ^t K_h(Z_{i,t}) {X_{i,t}(h) - μ_t(h)}
{Γ^R_{i,t} - α^R_{n,t} - (ζ^R_n)^T X_{i,t}(h)}` for one trajectory `ω`. -/
def psiN (M : Model) (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) (R : Resp) (ω : ℕ → Obs) : ℝ :=
  Real.sqrt h * ((Mpop M γ c K h Tn)⁻¹ *ᵥ (fun k => ∑ t ∈ range (Tn + 1),
    γ ^ t * Kh K h c (Zt ω t) * (Xreg h c ω t k - muT M c K h t k) *
      (Gam γ Tn R ω t - alphaN M γ c K h Tn R t - dotProduct (zetaN M γ c K h Tn R) (Xreg h c ω t)))) 0

/-! ## The unit-clustered sandwich estimator of Proposition 6 -/

/-- `(A_{i,t}, Z_{i,t} - c, A_{i,t}(Z_{i,t} - c))^T`. -/
def xraw (c : ℝ) (ω : ℕ → Obs) (t : ℕ) : Fin 3 → ℝ := ![At ω t, zc c ω t, At ω t * zc c ω t]

/-- `r(Z_{i,t})`: the regressor minus its time-specific kernel-weighted mean (the ratio is `0`
when the denominator is `0`). -/
def rvec (c : ℝ) (K : ℝ → ℝ) (h : ℝ) {n : ℕ} (D : Sample n) (i : Fin n) (t : ℕ) : Fin 3 → ℝ :=
  fun k => xraw c (D i) t k -
    (∑ j, kw K h c (Zt (D j) t) * xraw c (D j) t k) / ∑ j, kw K h c (Zt (D j) t)

/-- `(1/n) ∑_i ∑_{t=0}^{T_n} γ^t K(|Z_{i,t} - c|/h) r(Z_{i,t})^{⊗2}`. -/
def Mhat (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) {n : ℕ} (D : Sample n) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun k l => (1 / (n : ℝ)) * ∑ i, ∑ t ∈ range (Tn + 1),
    γ ^ t * kw K h c (Zt (D i) t) * rvec c K h D i t k * rvec c K h D i t l

/-- The residuals `ε̂^R_{i,t}` of the fitted regression (11). -/
def residHat (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) (R : Resp) {n : ℕ} (D : Sample n)
    (i : Fin n) (t : Fin (Tn + 1)) : ℝ :=
  llrResid γ c Tn R (D i) t (llrFit γ c K h Tn R D)

/-- `ψ̂^R_{n,i} = √h e_1^T (M̂)^{-1} ∑_{t=0}^{T_n} γ^t K(|Z_{i,t} - c|/h) r(Z_{i,t}) ε̂^R_{i,t}`. -/
def psiHat (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) (R : Resp) {n : ℕ} (D : Sample n)
    (i : Fin n) : ℝ :=
  Real.sqrt h * ((Mhat γ c K h Tn D)⁻¹ *ᵥ (fun k => ∑ t : Fin (Tn + 1),
    γ ^ (t : ℕ) * kw K h c (Zt (D i) t) * rvec c K h D i t k * residHat γ c K h Tn R D i t)) 0

/-- `V̂_{GH,n} = (1/n) ∑_i ψ̂^G_{n,i} ψ̂^H_{n,i}`. -/
def Vhat (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) (G H : Resp) {n : ℕ} (D : Sample n) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, psiHat γ c K h Tn G D i * psiHat γ c K h Tn H D i

/-- `V̂_{RD,n} = (V̂_{YY,n} + τ̂_RD^2 V̂_{AA,n} - 2 τ̂_RD V̂_{YA,n}) / (τ̂^A(h))^2`. -/
def VhatRD (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) {n : ℕ} (D : Sample n) : ℝ :=
  (Vhat γ c K h Tn .Y .Y D + tauHatRD γ c K h Tn D ^ 2 * Vhat γ c K h Tn .A .A D -
      2 * tauHatRD γ c K h Tn D * Vhat γ c K h Tn .Y .A D) / tauHat γ c K h Tn .A D ^ 2

/-- The standard normal quantile `z_q = inf {z : Φ(z) ≥ q}` (for `q ∈ (0, 1)` the set is
nonempty and bounded below, and `Φ(z_q) = q`). -/
def stdNormalQuantile (q : ℝ) : ℝ := sInf {z : ℝ | q ≤ cdf (gaussianReal 0 1) z}

end DynThreshRD

end



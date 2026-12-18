-- Prove2me | Definitions.hex_da.hex_aa.Def_SFTvsICL_Stat
-- name    : SFTvsICL_Stat
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:01.626551+00:00
-- url     : https://prove2.me/theorems/daaad444-8498-5d01-922c-d3b69b6c8986
-- title:
--   Statistical personalization models: pseudoinverse, pretraining prior, ICL, SFT, the error (2.5), Assumptions 3.1, 3.2, 3.5, Gaussian designs
-- statement:
--   The linear-Gaussian models of Section 2.1 (pp. 5–8) and the assumptions of Section 3 (pp. 10–13) and Appendix B.1 (pp. 36–37).
--
--   * $A^\dagger$ (`pinv`) is the Moore–Penrose pseudoinverse, the unique matrix with $AA^\dagger A=A$, $A^\dagger AA^\dagger=A^\dagger$ and $AA^\dagger$, $A^\dagger A$ symmetric.
--   * **Pretraining** (2.1)–(2.2): fixed rows $x_i$ of $X\in\mathbb R^{N\times d}$, $y_i=x_i^\top\theta_i+\epsilon_i$; $\theta_{\rm pre}=(X^\top X)^\dagger X^\top Y$, $\Sigma_{\rm pre}=(X^\top X)^\dagger X^\top\Omega X(X^\top X)^\dagger$, $\Omega=\sigma^2I_N+\mathrm{diag}(\|x_i\|^2_{\Sigma_\theta})$.
--   * **ICL** (p. 7): $\theta_{\rm ICL}=\theta_{\rm pre}+\Sigma_{\rm pre}\tilde X^\top(\tilde X\Sigma_{\rm pre}\tilde X^\top+\tilde\sigma^2I)^{-1}(\tilde Y-\tilde X\theta_{\rm pre})$, $\Sigma_{\rm ICL}=\Sigma_{\rm pre}-\Sigma_{\rm pre}\tilde X^\top(\tilde X\Sigma_{\rm pre}\tilde X^\top+\tilde\sigma^2I)^{-1}\tilde X\Sigma_{\rm pre}$.
--   * **SFT** (2.4), p. 8: $A=\tilde\sigma^{-2}\tilde X^\top\tilde X+\lambda\Sigma_{\rm pre}^\dagger$, $\theta_{\rm SFT}=A^\dagger(\tilde\sigma^{-2}\tilde X^\top\tilde Y+\lambda\Sigma_{\rm pre}^\dagger\theta_{\rm pre})$, $\Sigma_{\rm SFT}=A^\dagger(\lambda^2\Sigma_{\rm pre}^\dagger+\tilde\sigma^{-2}\tilde X^\top\tilde X)A^\dagger$.
--   * **Error (2.5)**: $E_a=\mathbb E\|\theta^*-\hat\theta_a\|^2$ with $\hat\theta_a=\theta_a+\omega_a$, $\omega_a\sim N(0,\Sigma_a)$. The expectation is over every source of randomness, all independent: the task parameters $\theta_i\sim N(\mu_\theta,\Sigma_\theta)$, the noises $\epsilon_i\sim N(0,\sigma^2)$ (so $\theta_{\rm pre}$ is random), the target $\theta^*\sim N(0,\Sigma^*)$, the noises $\tilde\epsilon_i\sim N(0,\tilde\sigma^2)$ of (2.3), and $\omega_a$. It is computed as a lower integral in $[0,\infty]$ (`sampleLaw`, `mse`, `errPre`, `errICL`, `errSFT`).
--   * **Assumption 3.1**: $V$ is orthogonal, $X^\top X=V\mathrm{diag}(\pi_1..\pi_r,0..0)V^\top$, $\tilde X^\top\tilde X=V\mathrm{diag}(s)V^\top$, $\Sigma^*=V\mathrm{diag}(\tau)V^\top$, $r\le d$, $\pi_i>0$ ($i\le r$), $s_i,\tau_i\ge0$.
--   * **Assumption 3.2**: $x_i^\top\Sigma_\theta x_i=c^2$ for every $i$.
--   * **Assumption 3.5**: $\tau_i=\tau$, $s_i=s$, $|v_i^\top\mu_\theta|=m$ for all $i\in[d]$ and $\pi_i=\pi$ for $i\le r$, with $\tau,s,m,\pi>0$.
--   * **Gaussian designs** (Proposition B.1): $G_X=V\mathrm{diag}(\pi_1..\pi_r,0..0)V^\top$, $G_{\tilde X}=V\mathrm{diag}(s)V^\top$. Under `IsGaussianDesign`, $V$ is orthogonal, $N,\tilde N\ge1$, $\pi_1\ge\dots\ge\pi_r>0$ and $s_i\ge0$. The rows of $X$ are i.i.d. $N(0,G_X/N)$, the rows of $\tilde X$ are i.i.d. $N(0,G_{\tilde X}/\tilde N)$, and $\tilde X$ is independent of $X$. $\|\cdot\|_2$ (`opNorm2`) is the operator norm.
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Section 2.1 (pp. 5–8, (2.1)–(2.5)), Assumptions 3.1, 3.2, 3.5 (pp. 10–13), Appendix B.1 (pp. 36–37)

import Mathlib

/-!
# Statistical models of LLM personalization (Section 2.1, Section 3, Appendix B)

Zhang, Yang and Bergemann, *Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium
Analysis of LLM Personalization under Congestion*, arXiv:2607.14371v1, Section 2.1 (pp. 5–8,
(2.1)–(2.5)), Section 3.1–3.2 (pp. 10–13, Assumptions 3.1, 3.2, 3.5), Appendix B (pp. 36–40).

Conventions.
* Vectors of `ℝ^d` are `Fin d → ℝ`; random vectors live in `EuclideanSpace ℝ (Fin d)` (`Vec d`),
  whose Gaussian laws are Mathlib's `multivariateGaussian` (mean, covariance matrix).
* `pinv A` is the Moore–Penrose pseudoinverse, defined by the four Penrose equations.
* The error (2.5) is the expectation of `‖θ* − θ̂_a‖²` over **all** independent sources of
  randomness of the model: the pretraining task parameters `θ_i ~ N(μθ, Sth)` and noises
  `ε_i ~ N(0, σ²)` (so `θ_pre` is random), the target task `θ* ~ N(0, Σ*)`, the personalization
  noises `ε̃_i ~ N(0, σ̃²)`, and the estimator noise `θ̂_a − θ_a ~ N(0, Σ_a)`. It is computed as a
  lower Lebesgue integral in `ℝ≥0∞`, so it is never a junk value.
-/

namespace SFTvsICL

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Random vectors of `ℝ^d`. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Moore–Penrose pseudoinverse -/

/-- `B` satisfies the four Penrose equations for `A`. -/
def IsPinv {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (B : Matrix n m ℝ) : Prop :=
  A * B * A = A ∧ B * A * B = B ∧ (A * B)ᵀ = A * B ∧ (B * A)ᵀ = B * A

open Classical in
/-- The Moore–Penrose pseudoinverse `A†` (p. 6): the unique matrix satisfying the Penrose
equations (it always exists; the `else` branch is never used). -/
noncomputable def pinv {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : Matrix n m ℝ :=
  if h : ∃ B, IsPinv A B then h.choose else 0

/-! ### Pretraining, ICL and SFT (Section 2.1) -/

variable {N Nt d : ℕ}

/-- `Ω = σ² I_N + diag(‖x_1‖²_{Sth}, …, ‖x_N‖²_{Sth})` of (2.2), `x_n` the rows of `X`. -/
def omegaMat (X : Matrix (Fin N) (Fin d) ℝ) (Sth : Matrix (Fin d) (Fin d) ℝ) (sig : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  sig ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ) + diagonal (fun n => X n ⬝ᵥ (Sth *ᵥ X n))

/-- Pretrained mean `θ_pre = (XᵀX)† Xᵀ Y` (p. 6). -/
noncomputable def thetaPre (X : Matrix (Fin N) (Fin d) ℝ) (Y : Fin N → ℝ) : Fin d → ℝ :=
  pinv (Xᵀ * X) *ᵥ (Xᵀ *ᵥ Y)

/-- Pretrained covariance `Σ_pre = (XᵀX)† Xᵀ Ω X (XᵀX)†`, (2.2). -/
noncomputable def sigmaPre (X : Matrix (Fin N) (Fin d) ℝ) (Sth : Matrix (Fin d) (Fin d) ℝ)
    (sig : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  pinv (Xᵀ * X) * Xᵀ * omegaMat X Sth sig * X * pinv (Xᵀ * X)

/-- ICL mean (p. 7): `θ_ICL = θ_pre + Σ_pre X̃ᵀ (X̃ Σ_pre X̃ᵀ + σ̃² I)⁻¹ (Ỹ − X̃ θ_pre)`. -/
noncomputable def thetaICL (Xt : Matrix (Fin Nt) (Fin d) ℝ) (Sp : Matrix (Fin d) (Fin d) ℝ)
    (sigt : ℝ) (θp : Fin d → ℝ) (Yt : Fin Nt → ℝ) : Fin d → ℝ :=
  θp + (Sp * Xtᵀ * (Xt * Sp * Xtᵀ + sigt ^ 2 • (1 : Matrix (Fin Nt) (Fin Nt) ℝ))⁻¹) *ᵥ
    (Yt - Xt *ᵥ θp)

/-- ICL covariance (p. 7): `Σ_ICL = Σ_pre − Σ_pre X̃ᵀ (X̃ Σ_pre X̃ᵀ + σ̃² I)⁻¹ X̃ Σ_pre`. -/
noncomputable def sigmaICL (Xt : Matrix (Fin Nt) (Fin d) ℝ) (Sp : Matrix (Fin d) (Fin d) ℝ)
    (sigt : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Sp - Sp * Xtᵀ * (Xt * Sp * Xtᵀ + sigt ^ 2 • (1 : Matrix (Fin Nt) (Fin Nt) ℝ))⁻¹ * Xt * Sp

/-- The SFT normal matrix `A = (1/σ̃²) X̃ᵀX̃ + λ Σ_pre†` (p. 7, Appendix B.4). -/
noncomputable def sftMat (Xt : Matrix (Fin Nt) (Fin d) ℝ) (Sp : Matrix (Fin d) (Fin d) ℝ)
    (sigt lam : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / sigt ^ 2) • (Xtᵀ * Xt) + lam • pinv Sp

/-- SFT mean (2.4): `θ_SFT = A† ((1/σ̃²) X̃ᵀ Ỹ + λ Σ_pre† θ_pre)`. -/
noncomputable def thetaSFT (Xt : Matrix (Fin Nt) (Fin d) ℝ) (Sp : Matrix (Fin d) (Fin d) ℝ)
    (sigt lam : ℝ) (θp : Fin d → ℝ) (Yt : Fin Nt → ℝ) : Fin d → ℝ :=
  pinv (sftMat Xt Sp sigt lam) *ᵥ ((1 / sigt ^ 2) • (Xtᵀ *ᵥ Yt) + lam • (pinv Sp *ᵥ θp))

/-- SFT covariance (p. 8): `Σ_SFT = A† (λ² Σ_pre† + (1/σ̃²) X̃ᵀX̃) A†`. -/
noncomputable def sigmaSFT (Xt : Matrix (Fin Nt) (Fin d) ℝ) (Sp : Matrix (Fin d) (Fin d) ℝ)
    (sigt lam : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  pinv (sftMat Xt Sp sigt lam) * (lam ^ 2 • pinv Sp + (1 / sigt ^ 2) • (Xtᵀ * Xt)) *
    pinv (sftMat Xt Sp sigt lam)

/-! ### The joint model and the error (2.5) -/

/-- One draw of every source of randomness: pretraining task parameters `(θ_i)_{i ≤ N}`,
pretraining noises `(ε_i)`, the target task `θ*`, personalization noises `(ε̃_i)_{i ≤ Ñ}`, and the
estimator noise `ω_a = θ̂_a − θ_a`. -/
abbrev Sample (N Nt d : ℕ) :=
  (Fin N → Vec d) × (Fin N → ℝ) × Vec d × (Fin Nt → ℝ) × Vec d

/-- The joint law: all sources independent, `θ_i ~ N(μθ, Sth)`, `ε_i ~ N(0, σ²)` ((2.1)),
`θ* ~ N(0, Σ*)`, `ε̃_i ~ N(0, σ̃²)` ((2.3)), estimator noise `~ N(0, Sa)`. -/
noncomputable def sampleLaw (N Nt : ℕ) (μθ : Vec d) (Sth : Matrix (Fin d) (Fin d) ℝ) (sig : ℝ)
    (Sstar : Matrix (Fin d) (Fin d) ℝ) (sigt : ℝ) (Sa : Matrix (Fin d) (Fin d) ℝ) :
    Measure (Sample N Nt d) :=
  (Measure.pi fun _ : Fin N => multivariateGaussian μθ Sth).prod
    ((Measure.pi fun _ : Fin N => gaussianReal 0 (sig ^ 2).toNNReal).prod
      ((multivariateGaussian 0 Sstar).prod
        ((Measure.pi fun _ : Fin Nt => gaussianReal 0 (sigt ^ 2).toNNReal).prod
          (multivariateGaussian 0 Sa))))

/-- Pretraining responses (2.1): `y_i = x_iᵀ θ_i + ε_i`. -/
def pretrainY (X : Matrix (Fin N) (Fin d) ℝ) (w : Sample N Nt d) : Fin N → ℝ :=
  fun n => X n ⬝ᵥ (fun j => w.1 n j) + w.2.1 n

/-- Personalization responses (2.3): `ỹ_i = x̃_iᵀ θ* + ε̃_i`. -/
def personalY (Xt : Matrix (Fin Nt) (Fin d) ℝ) (w : Sample N Nt d) : Fin Nt → ℝ :=
  Xt *ᵥ (fun j => w.2.2.1 j) + w.2.2.2.1

/-- The error (2.5) of an estimator `θ̂ = est + ω` (mean `est`, Gaussian noise `ω ~ N(0, Sa)`):
`E ‖θ* − θ̂‖²` under `sampleLaw … Sa`. -/
noncomputable def mse (law : Measure (Sample N Nt d)) (est : Sample N Nt d → Fin d → ℝ) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (∑ j, (w.2.2.1 j - (est w j + w.2.2.2.2 j)) ^ 2) ∂law

/-- `E_pre`: error of `θ̂_pre ~ N(θ_pre, Σ_pre)`. -/
noncomputable def errPre (Nt : ℕ) (X : Matrix (Fin N) (Fin d) ℝ)
    (μθ : Vec d) (Sth : Matrix (Fin d) (Fin d) ℝ) (sig : ℝ) (Sstar : Matrix (Fin d) (Fin d) ℝ)
    (sigt : ℝ) : ℝ≥0∞ :=
  mse (sampleLaw N Nt μθ Sth sig Sstar sigt (sigmaPre X Sth sig))
    (fun w => thetaPre X (pretrainY (Nt := Nt) X w))

/-- `E_ICL`: error of `θ̂_ICL ~ N(θ_ICL, Σ_ICL)`, (2.5). -/
noncomputable def errICL (X : Matrix (Fin N) (Fin d) ℝ) (Xt : Matrix (Fin Nt) (Fin d) ℝ)
    (μθ : Vec d) (Sth : Matrix (Fin d) (Fin d) ℝ) (sig : ℝ) (Sstar : Matrix (Fin d) (Fin d) ℝ)
    (sigt : ℝ) : ℝ≥0∞ :=
  mse (sampleLaw N Nt μθ Sth sig Sstar sigt (sigmaICL Xt (sigmaPre X Sth sig) sigt))
    (fun w => thetaICL Xt (sigmaPre X Sth sig) sigt (thetaPre X (pretrainY X w)) (personalY Xt w))

/-- `E^λ_SFT`: error of `θ̂_SFT ~ N(θ_SFT, Σ_SFT)` with regularization `λ`, (2.5). -/
noncomputable def errSFT (X : Matrix (Fin N) (Fin d) ℝ) (Xt : Matrix (Fin Nt) (Fin d) ℝ)
    (μθ : Vec d) (Sth : Matrix (Fin d) (Fin d) ℝ) (sig : ℝ) (Sstar : Matrix (Fin d) (Fin d) ℝ)
    (sigt lam : ℝ) : ℝ≥0∞ :=
  mse (sampleLaw N Nt μθ Sth sig Sstar sigt (sigmaSFT Xt (sigmaPre X Sth sig) sigt lam))
    (fun w => thetaSFT Xt (sigmaPre X Sth sig) sigt lam (thetaPre X (pretrainY X w))
      (personalY Xt w))

/-! ### Assumptions of Section 3 -/

/-- The pretraining spectrum `diag(π_1, …, π_r, 0, …, 0)`: index `i : Fin d` is `i + 1 ∈ [d]`. -/
def padSpec (r : ℕ) (pv : Fin d → ℝ) : Fin d → ℝ := fun i => if (i : ℕ) < r then pv i else 0

/-- `v_iᵀ μθ`, with `v_i` the `i`-th column of `V`. -/
def vdot (V : Matrix (Fin d) (Fin d) ℝ) (μθ : Vec d) (i : Fin d) : ℝ := ∑ j, V j i * μθ j

/-- Assumption 3.1 (spectral alignment, p. 10): an orthonormal `V` with
`XᵀX = V diag(π_1..π_r, 0..0) Vᵀ`, `X̃ᵀX̃ = V diag(s) Vᵀ`, `Σ* = V diag(τ) Vᵀ`, `r ≤ d`,
`π_i > 0` (`i ≤ r`), `s_i, τ_i ≥ 0`. -/
def Assumption31 (X : Matrix (Fin N) (Fin d) ℝ) (Xt : Matrix (Fin Nt) (Fin d) ℝ)
    (Sstar : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin d) (Fin d) ℝ) (r : ℕ)
    (pv s τ : Fin d → ℝ) : Prop :=
  V ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ r ≤ d ∧
  Xᵀ * X = V * diagonal (padSpec r pv) * Vᵀ ∧ Xtᵀ * Xt = V * diagonal s * Vᵀ ∧
  Sstar = V * diagonal τ * Vᵀ ∧
  (∀ i : Fin d, (i : ℕ) < r → 0 < pv i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ τ i)

/-- Assumption 3.2 (p. 11): `‖x_i‖²_{Sth} = x_iᵀ Sth x_i = c²` for every row `x_i` of `X`. -/
def Assumption32 (X : Matrix (Fin N) (Fin d) ℝ) (Sth : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) : Prop :=
  ∀ n, X n ⬝ᵥ (Sth *ᵥ X n) = c ^ 2

/-- Assumption 3.5 (isotropicity, p. 13): `τ_i = τ`, `s_i = s`, `|v_iᵀ μθ| = m` for all `i ∈ [d]`,
`π_i = π` for `i ∈ [r]`, with `τ, s, m, π > 0`. -/
def Assumption35 (V : Matrix (Fin d) (Fin d) ℝ) (μθ : Vec d) (r : ℕ) (pv s τv : Fin d → ℝ)
    (τ s0 m piv : ℝ) : Prop :=
  0 < τ ∧ 0 < s0 ∧ 0 < m ∧ 0 < piv ∧ (∀ i, τv i = τ) ∧ (∀ i, s i = s0) ∧
  (∀ i, |vdot V μθ i| = m) ∧ (∀ i : Fin d, (i : ℕ) < r → pv i = piv)

/-! ### Random Gaussian designs (Appendix B.1) -/

/-- The operator norm `‖A‖₂` of a square matrix (on `ℓ²`). -/
noncomputable def opNorm2 (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) A‖

/-- `G_X = V diag(π_1..π_r, 0..0) Vᵀ` (Proposition B.1). -/
def gramX (V : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) (pv : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  V * diagonal (padSpec r pv) * Vᵀ

/-- `G_X̃ = V diag(s_1..s_d) Vᵀ` (Proposition B.1). -/
def gramXt (V : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  V * diagonal s * Vᵀ

/-- The setting of Proposition B.1 (pp. 36–37): `V` orthogonal, `N, Ñ ≥ 1`,
`π_1 ≥ ⋯ ≥ π_r > 0` (`r ≤ d`), `s_i ≥ 0`; the rows of `X` are i.i.d. `N(0, G_X/N)`, the rows of
`X̃` are i.i.d. `N(0, G_X̃/Ñ)`, and `X̃` is independent of `X`. -/
structure IsGaussianDesign {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Matrix (Fin N) (Fin d) ℝ) (Xt : Ω → Matrix (Fin Nt) (Fin d) ℝ)
    (V : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) (pv s : Fin d → ℝ) : Prop where
  orth : V ∈ Matrix.orthogonalGroup (Fin d) ℝ
  one_le_N : 1 ≤ N
  one_le_Nt : 1 ≤ Nt
  r_le : r ≤ d
  pv_pos : ∀ i : Fin d, (i : ℕ) < r → 0 < pv i
  pv_anti : ∀ i j : Fin d, i ≤ j → (j : ℕ) < r → pv j ≤ pv i
  s_nonneg : ∀ i, 0 ≤ s i
  rows_indep : iIndepFun (fun n ω => WithLp.toLp 2 (X ω n)) P
  rows_law : ∀ n, HasLaw (fun ω => WithLp.toLp 2 (X ω n))
    (multivariateGaussian 0 ((1 / (N : ℝ)) • gramX V r pv)) P
  rowsT_indep : iIndepFun (fun n ω => WithLp.toLp 2 (Xt ω n)) P
  rowsT_law : ∀ n, HasLaw (fun ω => WithLp.toLp 2 (Xt ω n))
    (multivariateGaussian 0 ((1 / (Nt : ℝ)) • gramXt V s)) P
  indep : IndepFun (fun ω => Matrix.of.symm (X ω)) (fun ω => Matrix.of.symm (Xt ω)) P

end SFTvsICL



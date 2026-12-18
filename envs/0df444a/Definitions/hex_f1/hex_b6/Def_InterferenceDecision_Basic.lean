-- Prove2me | Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic
-- name    : InterferenceDecision_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:32.006517+00:00
-- url     : https://prove2.me/theorems/f1b60fc9-300b-5272-97a2-f1f186b27ad1
-- title:
--   Finite laws, convergence in probability and in distribution, the estimators (5), (6), (14), Φ_q and stochastic dominance (Definition 5.1)
-- statement:
--   **Finite laws.** For each sample size $N$ the observations live on a finite outcome space $\Omega_N$ with probability weights $w_N$; $P_N(E)=\sum_{\omega\in E}w_N(\omega)$ and $E_N[f\mid E]=\sum_{\omega\in E}w_N(\omega)f(\omega)/P_N(E)$.
--
--   **Convergence.** $f_N\to_p c$ means $P_N(|f_N-c|>\varepsilon)\to0$ for every $\varepsilon>0$. $f_N\Rightarrow\mu$ means $E_N[h(f_N)]\to\int h\,d\mu$ for every bounded continuous $h:\mathbb R\to\mathbb R$. $N(0,v)$ is Mathlib's `gaussianReal 0 v` (the Dirac mass at $0$ when $v=0$).
--
--   **Estimators** (p. 12, 15). For assignments $Z\in\{0,1\}^N$ and observations $Y\in\mathbb R^N$: $N_1=\sum_iZ_i$, $N_0=\sum_i(1-Z_i)$, $\bar Y(1)=\sum_iZ_iY_i/N_1$, $\bar Y(0)=\sum_i(1-Z_i)Y_i/N_0$,
--   $$\widehat{GTE}_N=\bar Y(1)-\bar Y(0)\ (5),\qquad \widehat{Var}_N=\frac{\sum_iZ_i(Y_i-\bar Y(1))^2}{N_1(N_1-1)}+\frac{\sum_i(1-Z_i)(Y_i-\bar Y(0))^2}{N_0(N_0-1)}\ (6),\qquad \hat T_N=\widehat{GTE}_N/\sqrt{\widehat{Var}_N}\ (14).$$
--   The Bernoulli($a$) probability of $Z$ is $\prod_ia^{Z_i}(1-a)^{1-Z_i}$.
--
--   **Quantile** (p. 15). $\Phi_q$ is the unique $x$ with $P(W\ge x)=q$ for $W\sim N(0,1)$ ($q\in(0,1)$).
--
--   **Stochastic dominance** (Definition 5.1, p. 25). For distributions $\nu,\mu$ on $\{0,\dots,K\}$, $\nu\succ_d\mu$ if $\sum_{k'\ge k}\nu(k')\ge\sum_{k'\ge k}\mu(k')$ for all $k$, with strict inequality for at least one $k$.
--
--   **Formalization Note.** The paper leaves $\widehat{GTE}_N$ undefined for $N_1=0$ or $N_0=0$ and $\widehat{Var}_N$ for $N_1\le1$ or $N_0\le1$; Lean's $x/0=0$ gives them the value $0$ there. The limit theorems are unaffected (the event has vanishing probability) and the finite-sample statements condition on the printed events. $N_1(N_1-1)$ is computed in $\mathbb R$. $\Phi_q$ takes the default value $0$ outside $q\in(0,1)$, where it is never used. Convergence is stated on the finite law of the first $N$ observations, which is all the statistics depend on.
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, §3.2 (5)-(6), §3.4 (14)-(15), Definition 5.1, pp. 12, 15, 25

import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal BoundedContinuousFunction

/-!
# Basic objects for *When Does Interference Matter?* (arXiv:2410.06580v4)

Finite laws and the two modes of convergence used by the limit theorems, the difference-in-means
estimator (5), the naive variance estimator (6), the t-statistic (14), Bernoulli assignment weights,
the standard normal upper quantile `Φ_q` of (15), and the stochastic dominance of Definition 5.1.
-/

namespace InterferenceDecision

/-! ## Finite laws and modes of convergence -/

open Classical in
/-- The probability `P(E) = ∑_{ω ∈ E} w ω` of an event `E` under a finite law with weights `w`. -/
noncomputable def probOf {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ ω, if E ω then w ω else 0

open Classical in
/-- The conditional expectation `E[f | E] = (∑_{ω ∈ E} w ω f ω) / P(E)` under a finite law with
weights `w`. It is used only for events of positive probability. -/
noncomputable def condExpOf {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Prop) (f : Ω → ℝ) : ℝ :=
  (∑ ω, if E ω then w ω * f ω else 0) / probOf w E

/-- Convergence in probability `f_N →p c` of statistics `f N` defined on finite outcome spaces
`Ω N` with laws `w N`: for every `ε > 0`, `P_N(|f_N − c| > ε) → 0` as `N → ∞`. -/
def ConvInProb {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ) (f : ∀ N, Ω N → ℝ)
    (c : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun N => probOf (w N) (fun ω => ε < |f N ω - c|)) atTop (𝓝 0)

/-- Convergence in distribution `f_N ⇒ μ` of statistics `f N` defined on finite outcome spaces
`Ω N` with laws `w N`: for every bounded continuous `h : ℝ → ℝ`,
`E_N[h(f_N)] = ∑_ω w N ω · h(f N ω) → ∫ h dμ` (weak convergence of the laws of `f_N` to `μ`). -/
def ConvInLaw {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ) (f : ∀ N, Ω N → ℝ)
    (μ : Measure ℝ) : Prop :=
  ∀ h : ℝ →ᵇ ℝ, Tendsto (fun N => ∑ ω, w N ω * h (f N ω)) atTop (𝓝 (∫ x, h x ∂μ))

/-- `ν` is a probability vector on a finite type: nonnegative entries summing to `1`. -/
def IsProbVec {S : Type*} [Fintype S] (ν : S → ℝ) : Prop :=
  (∀ s, 0 ≤ ν s) ∧ ∑ s, ν s = 1

/-! ## Bernoulli assignments and the estimators (5), (6), (14) -/

/-- The real value `1` or `0` of a Boolean (treatment indicator `Z_i`, booking outcome `Y_i`). -/
def zr (b : Bool) : ℝ := if b then 1 else 0

/-- The Bernoulli probability mass `r^b (1 − r)^{1−b}`: `r` if `b = 1`, `1 − r` if `b = 0`. -/
def bernPmf (r : ℝ) (b : Bool) : ℝ := if b then r else 1 - r

/-- The probability `∏_i a^{Z_i} (1 − a)^{1 − Z_i}` of the assignment vector `Z` when the
`Z_i` are i.i.d. Bernoulli(`a`) (Section 3.2, "Bernoulli customer randomization"). -/
def bernWeight {N : ℕ} (a : ℝ) (Z : Fin N → Bool) : ℝ :=
  ∏ i, bernPmf a (Z i)

/-- `N₁ = ∑_i Z_i`, the number of treated units. -/
def nTreat {N : ℕ} (Z : Fin N → Bool) : ℕ := (univ.filter fun i => Z i = true).card

/-- `N₀ = ∑_i (1 − Z_i)`, the number of control units. -/
def nCtrl {N : ℕ} (Z : Fin N → Bool) : ℕ := (univ.filter fun i => Z i = false).card

/-- `Ȳ(1) = ∑_i Z_i Y_i / N₁` (Section 3.2). Lean's `x / 0 = 0` makes it `0` when `N₁ = 0`, where the
paper leaves it undefined. -/
noncomputable def ybar1 {N : ℕ} (Z : Fin N → Bool) (Y : Fin N → ℝ) : ℝ :=
  (∑ i, zr (Z i) * Y i) / (nTreat Z : ℝ)

/-- `Ȳ(0) = ∑_i (1 − Z_i) Y_i / N₀` (Section 3.2). `0` when `N₀ = 0` (undefined in the paper). -/
noncomputable def ybar0 {N : ℕ} (Z : Fin N → Bool) (Y : Fin N → ℝ) : ℝ :=
  (∑ i, (1 - zr (Z i)) * Y i) / (nCtrl Z : ℝ)

/-- The difference-in-means estimator (5): `ĜTE_N = Ȳ(1) − Ȳ(0)`. -/
noncomputable def gteHat {N : ℕ} (Z : Fin N → Bool) (Y : Fin N → ℝ) : ℝ :=
  ybar1 Z Y - ybar0 Z Y

/-- The naive variance estimator (6):
`V̂ar_N = ∑_i Z_i (Y_i − Ȳ(1))² / (N₁(N₁ − 1)) + ∑_i (1 − Z_i)(Y_i − Ȳ(0))² / (N₀(N₀ − 1))`.
The products `N₁(N₁ − 1)`, `N₀(N₀ − 1)` are computed in `ℝ`; a term is `0` (Lean's `x / 0 = 0`) when
`N₁ ≤ 1` or `N₀ ≤ 1`, where the paper leaves `V̂ar_N` undefined. -/
noncomputable def varHat {N : ℕ} (Z : Fin N → Bool) (Y : Fin N → ℝ) : ℝ :=
  (∑ i, zr (Z i) * (Y i - ybar1 Z Y) ^ 2) / ((nTreat Z : ℝ) * ((nTreat Z : ℝ) - 1)) +
    (∑ i, (1 - zr (Z i)) * (Y i - ybar0 Z Y) ^ 2) / ((nCtrl Z : ℝ) * ((nCtrl Z : ℝ) - 1))

/-- The t-test statistic (14): `T̂_N = ĜTE_N / √(V̂ar_N)` (`0` when `V̂ar_N = 0`). -/
noncomputable def tStat {N : ℕ} (Z : Fin N → Bool) (Y : Fin N → ℝ) : ℝ :=
  gteHat Z Y / Real.sqrt (varHat Z Y)

open Classical in
/-- `Φ_q`, the upper `q`-quantile of the standard normal distribution (Section 3.4, after (15)):
the unique `x` with `P(W ≥ x) = q` for `W ∼ N(0, 1)`. For `q ∈ (0, 1)` this `x` exists and is
unique; the value `0` outside that range is never used. -/
noncomputable def stdNormalUpperQuantile (q : ℝ) : ℝ :=
  if h : ∃! x : ℝ, (gaussianReal 0 1).real (Set.Ici x) = q then h.exists.choose else 0

/-! ## Stochastic dominance (Definition 5.1) -/

/-- The upper tail `∑_{k' ≥ k} ν(k')` of a vector `ν` on `{0, …, K}`. -/
def tailSum {K : ℕ} (ν : Fin (K + 1) → ℝ) (k : Fin (K + 1)) : ℝ :=
  ∑ k' ∈ univ.filter (fun k' => k ≤ k'), ν k'

/-- Definition 5.1: `ν ≻_d μ` (`ν` stochastically dominates `μ`): for all `k`,
`∑_{k' ≥ k} ν(k') ≥ ∑_{k' ≥ k} μ(k')`, with strict inequality for at least one `k`. This is the
paper's **strict** dominance; `μ ≺_d ν` is written `StochDom ν μ`. -/
def StochDom {K : ℕ} (ν μ : Fin (K + 1) → ℝ) : Prop :=
  (∀ k, tailSum μ k ≤ tailSum ν k) ∧ ∃ k, tailSum μ k < tailSum ν k

end InterferenceDecision



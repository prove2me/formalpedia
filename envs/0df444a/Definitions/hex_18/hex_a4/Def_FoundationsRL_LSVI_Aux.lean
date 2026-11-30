-- Prove2me | Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux
-- name    : FoundationsRL_LSVI_Aux
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:37:08.140233+00:00
-- url     : https://prove2.me/theorems/18a4b8a6-7c0b-46d4-b77f-a350f640aff9
-- title:
--   LSVI-UCB analysis: value class (7.10), regression noise, concentration event, regret martingale
-- statement:
--   Auxiliary objects for the analysis of LSVI-UCB in low-rank MDPs (Foster & Rakhlin, §7.2).
--
--   1. **Clipping.** $\mathrm{clip}(x)=\max\{0,\min\{x,1\}\}$.
--
--   2. **Value functions of the class (7.10).** For $\theta\in\mathbb R^d$ and a $d\times d$ matrix $\Lambda$,
--   $$V_{\theta,\Lambda}(x)=\sup_{b\in\mathcal A}\mathrm{clip}\Big(\langle\phi(x,b),\theta\rangle+\sqrt{\phi(x,b)^\top\Lambda\,\phi(x,b)}\Big).$$
--   With $\Lambda=R\,(\Sigma^t_{h})^{-1}$ and $\theta=\hat\theta^t_{h}$ this is $\max_b\bar Q^t_{h}(x,b)$ whenever $\bar Q^t_h\ge0$.
--
--   3. **Regression noise.** For data $(s^i_h,a^i_h,r^i_h)$ and a value function $V$,
--   $$\eta^i_h(V)=r^i_h-\mathbb E[r_h\mid s^i_h,a^i_h]+\mathbf 1\{h<H\}\Big(V(s^i_{h+1})-\sum_{y}P^M_h(y\mid s^i_h,a^i_h)V(y)\Big).$$
--
--   4. **Concentration event.** $\mathrm{ConcEvent}(R_c,B)$ holds when for every episode $t\in[T]$, layer $h\in[H]$, every $\theta$ with $\|\theta\|\le2\sqrt d$, every $\Lambda$ with $|\Lambda_{ij}|\le R_c$, and every $\Delta$ with $\|\Delta\|\le4\sqrt d$,
--   $$\sum_{i<t}\eta^i_h(V_{\theta,\Lambda})\langle\phi(s^i_h,a^i_h),\Delta\rangle\le\frac14\sum_{i<t}\langle\phi(s^i_h,a^i_h),\Delta\rangle^2+B.$$
--   This is the uniform-convergence event behind Lemma 27 (pp. 135–136), stated directly for the least-squares basic inequality.
--
--   5. **Clipped value gap and regret martingale.** $g^t_h(x)=\mathrm{clip}\big(\bar Q^t_h(x,\hat\pi^t_h(x))-Q^{M,\hat\pi^t}_h(x,\hat\pi^t_h(x))\big)$, and the martingale difference at slot $(t,h)$, $0\le h<H$, is $\xi^t_0=\mathbb E_{y\sim d_1}g^t_1(y)-g^t_1(s^t_1)$ and $\xi^t_h=\mathbb E_{y\sim P^M_h(\cdot\mid s^t_h,a^t_h)}g^t_{h+1}(y)-g^t_{h+1}(s^t_{h+1})$ for $h\ge1$. These are the terms controlled by the Azuma–Hoeffding step of the proof of Proposition 46 (p. 137), applied to residuals clipped at $1$.
--
--   **Formalization Note.** $\sup_b$ is `⨆ b`; series are `tsum`.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §7.2.2, pp. 134–137, class (7.10) and proofs of Lemma 27 and Proposition 46

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace

open MeasureTheory Matrix

namespace FoundationsRL.LSVI

variable {S A : Type*} {d : ℕ}

/-- Clipping to `[0, 1]`: `clip01 x = max 0 (min x 1)`. -/
noncomputable def clip01 (x : ℝ) : ℝ := max 0 (min x 1)

/-- The value function `V_{θ,Λ}(x) = sup_b clip01(⟨ϕ(x,b), θ⟩ + √(ϕ(x,b)ᵀ Λ ϕ(x,b)))` of the
class (7.10) (with `Λ = R Σ⁻¹`), clipped to `[0, 1]`. -/
noncomputable def vfun (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d))
    (Λ : Matrix (Fin d) (Fin d) ℝ) (x : S) : ℝ :=
  ⨆ b, clip01 (inner ℝ (ϕ x b) θ +
    Real.sqrt (WithLp.ofLp (ϕ x b) ⬝ᵥ (Λ *ᵥ WithLp.ofLp (ϕ x b))))

/-- The regression noise of episode `i` at layer `h` for the value function `V`:
`r^i_h - E[r_h | s^i_h, a^i_h] + V(s^i_{h+1}) - Σ_y P_h(y | s^i_h, a^i_h) V(y)`, where the
transition part is present only for `h < H`. -/
noncomputable def noise (M : EpisodicMDP S A) (H : ℕ) (s : ℕ → ℕ → S) (r : ℕ → ℕ → ℝ)
    (a : ℕ → ℕ → A) (V : S → ℝ) (i h : ℕ) : ℝ :=
  r i h - M.meanReward h (s i h) (a i h) +
    if h < H then V (s i (h + 1)) - ∑' y, (M.P h (s i h) (a i h) y).toReal * V y else 0

/-- The uniform concentration event: for every episode `t`, layer `h`, value function of the
class with `‖θ‖ ≤ 2√d` and `|Λ_ij| ≤ Rc`, and direction `‖Δ‖ ≤ 4√d`,
`Σ_{i<t} η^i_h(V) ⟨ϕ^i_h, Δ⟩ ≤ (1/4) Σ_{i<t} ⟨ϕ^i_h, Δ⟩² + B`. -/
def ConcEvent (M : EpisodicMDP S A) (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (H T : ℕ)
    (s : ℕ → ℕ → S) (r : ℕ → ℕ → ℝ) (a : ℕ → ℕ → A) (Rc B : ℝ) : Prop :=
  ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H, ∀ θ : EuclideanSpace ℝ (Fin d),
    ‖θ‖ ≤ 2 * Real.sqrt d → ∀ Λ : Matrix (Fin d) (Fin d) ℝ, (∀ i j, |Λ i j| ≤ Rc) →
    ∀ Δ : EuclideanSpace ℝ (Fin d), ‖Δ‖ ≤ 4 * Real.sqrt d →
      ∑ i ∈ Finset.Ico 1 t, noise M H s r a (vfun ϕ θ Λ) i h * inner ℝ (ϕ (s i h) (a i h)) Δ ≤
        (1 / 4) * ∑ i ∈ Finset.Ico 1 t, (inner ℝ (ϕ (s i h) (a i h)) Δ) ^ 2 + B

/-- The clipped value gap `clip01(Q̄^t_h(x, π̂^t_h(x)) - Q^{M,π̂^t}_h(x, π̂^t_h(x)))`. -/
noncomputable def gapClip (M : EpisodicMDP S A) (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (H : ℕ) (s : ℕ → ℕ → S) (pol : ℕ → ℕ → S → A) (θhat : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (t h : ℕ) (x : S) : ℝ :=
  clip01 (Qbar ϕ R H s (fun j k => pol j k (s j k)) θhat t h x (pol t h x) -
    M.Qdet H (pol t) h x (pol t h x))

/-- The martingale difference of the regret analysis at slot `(t, h)`, `0 ≤ h < H`:
for `h = 0`, `E_{y∼d₁} g^t_1(y) - g^t_1(s^t_1)`; for `h ≥ 1`,
`E_{y∼P_h(·|s^t_h,a^t_h)} g^t_{h+1}(y) - g^t_{h+1}(s^t_{h+1})`, where `g = gapClip`. -/
noncomputable def regMart (M : EpisodicMDP S A) (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (H : ℕ) (s : ℕ → ℕ → S) (pol : ℕ → ℕ → S → A) (θhat : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (t h : ℕ) : ℝ :=
  if h = 0 then
    (∑' y, (M.d1 y).toReal * gapClip M ϕ R H s pol θhat t 1 y) -
      gapClip M ϕ R H s pol θhat t 1 (s t 1)
  else
    (∑' y, (M.P h (s t h) (pol t h (s t h)) y).toReal * gapClip M ϕ R H s pol θhat t (h + 1) y) -
      gapClip M ϕ R H s pol θhat t (h + 1) (s t (h + 1))

end FoundationsRL.LSVI



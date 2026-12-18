-- Prove2me | Definitions.hex_e6.hex_68.Def_AuctionsExperiments_Payoff
-- name    : AuctionsExperiments_Payoff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:00.582969+00:00
-- url     : https://prove2.me/theorems/e66835f7-b9ce-52c0-8d19-a07f6ef19afc
-- title:
--   Section 4, pp. 20-21 — monotone decision problems, the value U(D, ·), the prediction loss L and L∅, partial bid observation
-- statement:
--   A **monotone decision problem** $D=(A,u)$ over a state space $\Theta$: the action set $A\subseteq\mathbb R$ is finite and nonempty or a compact interval; $u:A\times\Theta\to\mathbb R$ is continuous; for each $\theta\in\Theta$, $u(\cdot,\theta)$ is single-peaked (strictly increasing up to and strictly decreasing after its peak $a^*(\theta)\in A$) and $a^*$ is increasing in $\theta$. It is **concave** if $A$ is a compact interval and every $u(\cdot,\theta)$ is strictly concave. For an experiment $H=(H_\theta)$ on a measurable space $X$ and a prior $q_0$, $U(D,H)=\sup_\sigma\int\!\int u(\sigma(x),\theta)\,dH_\theta(x)\,dq_0(\theta)$, the supremum over measurable $\sigma:X\to A$ (the paper writes max). $n$ i.i.d. bids from $G_\theta$ form the experiment $\theta\mapsto G_\theta^{\otimes n}$; observing a fixed set $K$ of bid order statistics $(b_{(k)})_{k\in K}$ gives its image under $b\mapsto(b_{(k)})_{k\in K}$. For the prediction problem with $A=\Theta$ and loss $\ell$, $L(G)=\inf_\sigma E[\ell(|\sigma(b_1,\dots,b_n)-\theta|)]$ over measurable $\sigma:\mathbb R^n\to\Theta$, and $L_\emptyset=\inf_{\hat\theta\in\Theta}E[\ell(|\hat\theta-\theta|)]$ (computed in $[0,\infty]$). A prior with density $q$ on $\Theta$ is $q(\theta)\,d\theta$ restricted to $\Theta$.
-- source:
--   arXiv:2609.21168v1, Section 4, pp. 20-21; Online Appendix B.2, p. 2 (PDF 47)

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

noncomputable section

namespace AuctionsExperiments

/-! Payoff implications (Section 4, pp. 20-22, and Online Appendix B.1-B.2, pp. 1-2 = PDF 46-47
of arXiv:2609.21168v1): monotone decision problems, the value of an experiment `U(D, ·)`, the
prediction loss `L(·)` and the no-information loss `L_∅`, and the laws of selected bid order
statistics. -/

/-- A monotone decision problem `D = (A, u)` over the state space `Θ` (p. 20, after Karlin and
Rubin 1956): the action set `A ⊆ ℝ` is finite (and nonempty) or a compact interval;
`u : A × Θ → ℝ` is continuous, and for every `θ ∈ Θ`, `u(·, θ)` is single-peaked with peak
`a*(θ) = argmax_{a ∈ A} u(a, θ)` (strictly increasing below the peak and strictly decreasing
above it), the peak `a*(θ)` being increasing in `θ`. -/
structure MonotoneDP (Θ : Set ℝ) where
  /-- the action set `A` -/
  A : Set ℝ
  /-- the utility `u(a, θ)` -/
  u : ℝ → ℝ → ℝ
  A_cases : (A.Finite ∧ A.Nonempty) ∨ ∃ a₀ a₁ : ℝ, a₀ ≤ a₁ ∧ A = Icc a₀ a₁
  u_continuousOn : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) (A ×ˢ Θ)
  /-- the peak `a*(θ)` -/
  peak : ℝ → ℝ
  peak_mem : ∀ θ ∈ Θ, peak θ ∈ A
  peak_monotoneOn : MonotoneOn peak Θ
  strictMonoOn_below : ∀ θ ∈ Θ, StrictMonoOn (fun a => u a θ) (A ∩ Iic (peak θ))
  strictAntiOn_above : ∀ θ ∈ Θ, StrictAntiOn (fun a => u a θ) (A ∩ Ici (peak θ))

/-- A concave monotone decision problem (Online Appendix B.2, p. 3 = PDF 48): `A` is an interval
and every `u(·, θ)`, `θ ∈ Θ`, is strictly concave on `A`. -/
def MonotoneDP.IsConcave {Θ : Set ℝ} (D : MonotoneDP Θ) : Prop :=
  (∃ a₀ a₁ : ℝ, a₀ ≤ a₁ ∧ D.A = Icc a₀ a₁) ∧ ∀ θ ∈ Θ, StrictConcaveOn ℝ D.A (fun a => D.u a θ)

/-- The value `U(D, H) = max_σ E[u(σ(x), θ)]` of observing one signal `x ∼ H_θ` before acting
(p. 20; Online Appendix p. 1), with `θ ∼ q0`: the supremum over measurable decision rules
`σ : X → A` of the expected utility. -/
def valueOfInfo {X : Type*} [MeasurableSpace X] {Θ : Set ℝ} (D : MonotoneDP Θ) (q0 : Measure ℝ)
    (H : ℝ → Measure X) : ℝ :=
  ⨆ σ : {σ : X → ℝ // Measurable σ ∧ ∀ x, σ x ∈ D.A}, ∫ θ, ∫ x, D.u (σ.1 x) θ ∂(H θ) ∂q0

/-- `n` bids drawn i.i.d. from `G_θ` given the state `θ` (p. 10). -/
def iidBids (n : ℕ) (G : ℝ → Measure ℝ) : ℝ → Measure (Fin n → ℝ) :=
  fun θ => Measure.pi (fun _ : Fin n => G θ)

/-- Partial bid observation (Online Appendix B.2, p. 2 = PDF 47): for a fixed set `K` of ranks
(Lean rank `k` = paper rank `k + 1`), the law of the order statistics `(b_(k))_{k ∈ K}` of a bid
profile with law `H_θ`. -/
def orderStatLaw (n : ℕ) (K : Finset (Fin n)) (H : ℝ → Measure (Fin n → ℝ)) :
    ℝ → Measure (K → ℝ) :=
  fun θ => (H θ).map (fun b k => orderStat b (k.1.val + 1))

/-- The prediction loss `L(G) = min_σ E[ℓ(|σ(b_1,…,b_n) − θ|)]` (Section 4.1, p. 21), with
`θ ∼ q0`, `b_i` i.i.d. `G_θ`, and the infimum over measurable predictors `σ : ℝ^n → Θ`. -/
def predLoss {n : ℕ} (Θ : Set ℝ) (l : ℝ → ℝ) (q0 : Measure ℝ) (G : ℝ → Measure ℝ) : ℝ≥0∞ :=
  ⨅ σ : {σ : (Fin n → ℝ) → ℝ // Measurable σ ∧ ∀ b, σ b ∈ Θ},
    ∫⁻ θ, ∫⁻ b, ENNReal.ofReal (l |σ.1 b - θ|) ∂(iidBids n G θ) ∂q0

/-- The no-information loss `L_∅ = min_{θ̂ ∈ Θ} E[ℓ(|θ̂ − θ|)]` (p. 21). -/
def noInfoLoss (Θ : Set ℝ) (l : ℝ → ℝ) (q0 : Measure ℝ) : ℝ≥0∞ :=
  ⨅ t ∈ Θ, ∫⁻ θ, ENNReal.ofReal (l |t - θ|) ∂q0

/-- The prior on `Θ` with density `q` (Section 4.1, p. 21): `q0(dθ) = q(θ) dθ` on `Θ`. -/
def priorOfDensity (Θ : Set ℝ) (q : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict Θ).withDensity (fun θ => ENNReal.ofReal (q θ))

end AuctionsExperiments



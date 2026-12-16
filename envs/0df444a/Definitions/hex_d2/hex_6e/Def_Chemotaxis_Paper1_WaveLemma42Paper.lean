-- Prove2me | Definitions.hex_d2.hex_6e.Def_Chemotaxis_Paper1_WaveLemma42Paper
-- name    : Chemotaxis_Paper1_WaveLemma42Paper
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:21:16.422297+00:00
-- url     : https://prove2.me/theorems/d26e72b2-135d-5198-9c86-f0275422d1dd
-- title:
--   Exponential lower barriers and elliptic tail bounds for chemotactic traveling waves
-- statement:
--   For nonpositive chemotactic sensitivity, the bundle defines a three-regime loss coefficient, a speed factor, and a threshold for the amplitude of an exponential lower barrier. Write $q=\gamma\kappa$. The coefficient and threshold are
--   $$
--   A=\begin{cases}
--   (1-q^2)^{-1} & q<1,\\
--   M^\gamma+\tfrac34 & q=1,\\
--   M^\gamma+\dfrac{q}{q^2-1} & q>1,
--   \end{cases}
--   \qquad K=\bigl[1+m(\kappa+\widetilde\kappa)\bigr]A,
--   \qquad \Delta=c\widetilde\kappa-\widetilde\kappa^2-1,
--   \qquad D_{\min}=\frac{1+|\chi|K}{\Delta}.
--   $$
--   The hypotheses are $0<\kappa<1$, $\kappa<\widetilde\kappa\le\min\{(1+\alpha)\kappa,m\kappa+\tfrac12,1\}$, $M\ge1$, $c=\kappa+\kappa^{-1}$, $\chi\le0$, and $\alpha\le m+\gamma-1$, with $m\ge1$ and $\gamma\ge1$. Auxiliary facts give $\widetilde\kappa\le(m+\gamma)\kappa$, $\Delta>0$, $K\ge0$, and $D_{\min}>0$. The nonnegativity of $K$ also holds whenever $M,\kappa,\widetilde\kappa,m,\gamma$ are nonnegative. For $D>D_{\min}$, the function $W(x)=e^{-\kappa x}-De^{-\widetilde\kappa x}$ is positive on $x>x_-=\log D/(\widetilde\kappa-\kappa)$ and satisfies $|W'(x)|\le(\kappa+\widetilde\kappa)e^{-\kappa x}$ there.
--
--   The elliptic estimates concern the field $V=(\tfrac12 e^{-|\cdot|})*u^\gamma$ on $\mathbb R$. For every admissible trapped profile $u$, both $V(x)$ and $|V'(x)|$ are bounded above for every $x\ge0$ by $Ae^{-qx}$ if $q<1$, $Ae^{-x/2}$ if $q=1$, and $Ae^{-x}$ if $q>1$. For every admissible nonincreasing trapped profile, the uniform bounds on the whole line are $0\le V\le M^\gamma$, $|V'|\le M^\gamma$, and $|V''|\le2M^\gamma$, and $V(x)\ge V(y)$ whenever $x\le y$. The cap $m\kappa+\tfrac12$ is conservative rather than a sharp flux exponent. Away from resonance the sharp exponent is $m\kappa+\min\{q,1\}$, while at resonance the estimate absorbs the factor $xe^{-x}$ into a multiple of $e^{-x/2}$.
--
--   The loss estimates are stated for every admissible trapped profile $u$ and then for every $x>x_-$. They bound $W^{1+\alpha}$ by $e^{-\widetilde\kappa x}$ and $mW^{m-1}|V'||W'|+W^{m+\gamma}$ by $Ke^{-\widetilde\kappa x}$, respectively. A separate set of definitions specifies the hypotheses, adverse terms, and pointwise estimates for positive chemotactic sensitivity.
--
--   The threshold makes the linear contribution dominate the combined logistic and adverse chemotactic losses. In the nonpositive sensitivity case, the remaining term $-\chi W^mV$ is nonnegative, so the traveling-wave operator on $W$ is bounded below on the open half-line by $\bigl(D\Delta-1-|\chi|K\bigr)e^{-\widetilde\kappa x}$. The scalar coefficient is strictly positive whenever $\Delta>0$ and $D>D_{\min}$, independently of the elliptic estimates.
--
--   See also Shen (arXiv 2605.04401v1), Lemma 4.2, PDF p. 27.
-- source:
--   Chemotaxis/Paper1/WaveLemma42Paper.lean, lines 14-2472, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b9.hex_be.Def_Chemotaxis_Paper1_WaveEllipticMono
import Definitions.hex_cb.hex_26.Def_Chemotaxis_Paper1_WavePaperWaveDerivative
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
/-- The paper's three-case constant in Lemma 4.2.  This is deliberately
separate from the older `subsolutionK`, whose supercritical branch is different. -/
def paperSubsolutionK (M κ κtilde m gamma : ℝ) : ℝ :=
  let prefactor := m * (κtilde + κ) + 1
  if gamma * κ = 1 then
    prefactor * (M ^ gamma + 3 / 4)
  else if gamma * κ < 1 then
    prefactor * (1 / (1 - gamma ^ 2 * κ ^ 2))
  else
    prefactor *
      ((M ^ gamma * (κ ^ 2 * gamma ^ 2 - 1) + gamma * κ) /
        (κ ^ 2 * gamma ^ 2 - 1))
def paperSpeedDenominator (c κtilde : ℝ) : ℝ :=
  c * κtilde - κtilde ^ 2 - 1
/-- The exact lower-barrier threshold `D_min` from the paper. -/
def paperDMin (χ M κ κtilde m gamma c : ℝ) : ℝ :=
  (1 + |χ| * paperSubsolutionK M κ κtilde m gamma) /
    paperSpeedDenominator c κtilde
/-- The exact hypotheses displayed in the paper for the negative-chemotaxis
lower-barrier estimate.

The entry `m * κ + 1 / 2` is a uniform conservative cap, not a claim that the
sharp Green-flux exponent is always `m * κ + 1 / 2`.  For the normalized
kernel `exp (-|x|) / 2`, the sharp nonresonant exponent is
`m * κ + min (gamma * κ) 1`.  In the subcritical range `gamma * κ ≤ 1 / 2`,
the simultaneous logistic cap and `alpha ≤ m + gamma - 1` already imply
`κtilde ≤ (m + gamma) * κ`; above that range the displayed half-cap is no
larger than the sharp flux rate.  At `gamma * κ = 1`, the half loss is the
standard relaxation of `x * exp (-x)` to a multiple of `exp (-x / 2)`.
-/
structure PaperLemma42ExactConditions
    (p : CMParams) (c κ κtilde M : ℝ) : Prop where
  hκ0 : 0 < κ
  hκ1 : κ < 1
  hgap : κ < κtilde
  hrange : κtilde ≤ min ((1 + p.α) * κ) (min (p.m * κ + 1 / 2) 1)
  hM : 1 ≤ M
  hc : c = κ + κ⁻¹
  hχ : p.χ ≤ 0
  hα_le : p.α ≤ p.m + p.γ - 1
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
namespace PaperLemma42ExactConditions
theorem kappaTilde_le_one
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PaperLemma42ExactConditions p c κ κtilde M) :
    κtilde ≤ 1 := by
  exact le_trans h.hrange
      (le_trans (min_le_right _ _) (min_le_right _ _))
theorem kappaTilde_le_one_plus_alpha_mul_kappa
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PaperLemma42ExactConditions p c κ κtilde M) :
    κtilde ≤ (p.α + 1) * κ := by
  have hle : κtilde ≤ (1 + p.α) * κ :=
    le_trans h.hrange (min_le_left _ _)
  convert hle using 1
  ring
theorem kappaTilde_le_m_gamma_mul_kappa
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PaperLemma42ExactConditions p c κ κtilde M) :
    κtilde ≤ (p.m + p.γ) * κ := by
  have hle := h.kappaTilde_le_one_plus_alpha_mul_kappa
  have hcoef : p.α + 1 ≤ p.m + p.γ := by linarith [h.hα_le]
  exact le_trans hle (mul_le_mul_of_nonneg_right hcoef h.hκ0.le)
theorem kappaTilde_le_m_kappa_add_half
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PaperLemma42ExactConditions p c κ κtilde M) :
    κtilde ≤ p.m * κ + 1 / 2 := by
  exact le_trans h.hrange
    (le_trans (min_le_right _ _) (min_le_left _ _))
theorem den_pos
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PaperLemma42ExactConditions p c κ κtilde M) :
    0 < paperSpeedDenominator c κtilde := by
  simpa [paperSpeedDenominator] using
    lowerBarrierRaw_speed_denominator_pos h.hκ0 h.hκ1 h.hgap
      h.kappaTilde_le_one h.hc
end PaperLemma42ExactConditions
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
theorem paperSubsolutionK_eq_critical
    {M κ κtilde m gamma : ℝ} (hγκ : gamma * κ = 1) :
    paperSubsolutionK M κ κtilde m gamma =
      (m * (κtilde + κ) + 1) * (M ^ gamma + 3 / 4) := by
  simp [paperSubsolutionK, hγκ]
theorem paperSubsolutionK_eq_subcritical
    {M κ κtilde m gamma : ℝ} (hγκ : gamma * κ < 1) :
    paperSubsolutionK M κ κtilde m gamma =
      (m * (κtilde + κ) + 1) * (1 / (1 - gamma ^ 2 * κ ^ 2)) := by
  have hne : ¬ gamma * κ = 1 := ne_of_lt hγκ
  simp [paperSubsolutionK, hne, hγκ]
theorem paperSubsolutionK_eq_supercritical
    {M κ κtilde m gamma : ℝ} (hγκ : 1 < gamma * κ) :
    paperSubsolutionK M κ κtilde m gamma =
      (m * (κtilde + κ) + 1) *
        ((M ^ gamma * (κ ^ 2 * gamma ^ 2 - 1) + gamma * κ) /
          (κ ^ 2 * gamma ^ 2 - 1)) := by
  have hne : ¬ gamma * κ = 1 := ne_of_gt hγκ
  have hnlt : ¬ gamma * κ < 1 := not_lt.mpr hγκ.le
  simp [paperSubsolutionK, hne, hnlt]
theorem paperSubsolutionK_nonneg
    {M κ κtilde m gamma : ℝ}
    (hM : 0 ≤ M) (hκ : 0 ≤ κ) (hκtilde : 0 ≤ κtilde)
    (hm : 0 ≤ m) (hgamma : 0 ≤ gamma) :
    0 ≤ paperSubsolutionK M κ κtilde m gamma := by
  unfold paperSubsolutionK
  have hpref : 0 ≤ m * (κtilde + κ) + 1 := by
    have hmk : 0 ≤ m * (κtilde + κ) :=
      mul_nonneg hm (add_nonneg hκtilde hκ)
    linarith
  by_cases heq : gamma * κ = 1
  · rw [if_pos heq]
    exact mul_nonneg hpref
      (add_nonneg (Real.rpow_nonneg hM gamma) (by norm_num))
  · rw [if_neg heq]
    by_cases hlt : gamma * κ < 1
    · rw [if_pos hlt]
      have hgk_nonneg : 0 ≤ gamma * κ := mul_nonneg hgamma hκ
      have hden_pos : 0 < 1 - gamma ^ 2 * κ ^ 2 := by
        have hs : (gamma * κ) ^ 2 < 1 := by nlinarith
        nlinarith
      exact mul_nonneg hpref (one_div_pos.mpr hden_pos).le
    · rw [if_neg hlt]
      have hge : 1 ≤ gamma * κ := le_of_not_gt hlt
      have hgt : 1 < gamma * κ := by
        exact lt_of_le_of_ne hge (fun h => heq h.symm)
      have hden_pos : 0 < κ ^ 2 * gamma ^ 2 - 1 := by
        have hs : 1 < (gamma * κ) ^ 2 := by nlinarith
        nlinarith
      have hgk_nonneg : 0 ≤ gamma * κ := by linarith
      have hnum_nonneg :
          0 ≤ M ^ gamma * (κ ^ 2 * gamma ^ 2 - 1) + gamma * κ :=
        add_nonneg
          (mul_nonneg (Real.rpow_nonneg hM gamma) hden_pos.le)
          hgk_nonneg
      exact mul_nonneg hpref (div_nonneg hnum_nonneg hden_pos.le)
theorem paperSubsolutionK_nonneg_of_conditions
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PaperLemma42ExactConditions p c κ κtilde M) :
    0 ≤ paperSubsolutionK M κ κtilde p.m p.γ :=
  paperSubsolutionK_nonneg
    (le_trans zero_le_one h.hM) h.hκ0.le (le_trans h.hκ0.le h.hgap.le)
    (le_trans zero_le_one p.hm) (le_trans zero_le_one p.hγ)
theorem paperDMin_pos_of_conditions
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PaperLemma42ExactConditions p c κ κtilde M) :
    0 < paperDMin p.χ M κ κtilde p.m p.γ c := by
  unfold paperDMin
  have hnum_pos :
      0 < 1 + |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ := by
    have hmul_nonneg :
        0 ≤ |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ :=
      mul_nonneg (abs_nonneg p.χ) (paperSubsolutionK_nonneg_of_conditions h)
    linarith
  exact div_pos hnum_pos h.den_pos
theorem D_pos_of_paperDMin_lt
    {p : CMParams} {c κ κtilde M D : ℝ}
    (h : PaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D) :
    0 < D :=
  lt_trans (paperDMin_pos_of_conditions h) hD
theorem lowerBarrierRaw_pos_on_paper_region
    {p : CMParams} {c κ κtilde M D x : ℝ}
    (h : PaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hx : x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D)) :
    0 < lowerBarrierRaw κ κtilde D x := by
  exact lowerBarrierRaw_pos_of_xminus_lt
    (sub_pos.mpr h.hgap) (D_pos_of_paperDMin_lt h hD) hx
theorem lowerBarrierRaw_nonneg_on_paper_region
    {p : CMParams} {c κ κtilde M D x : ℝ}
    (h : PaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hx : x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D)) :
    0 ≤ lowerBarrierRaw κ κtilde D x :=
  (lowerBarrierRaw_pos_on_paper_region h hD hx).le
theorem lowerBarrierRaw_deriv_abs_le_on_paper_region
    {p : CMParams} {c κ κtilde M D x : ℝ}
    (h : PaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hx : x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D)) :
    |deriv (lowerBarrierRaw κ κtilde D) x| ≤
      (κ + κtilde) * Real.exp (-κ * x) := by
  have hDpos : 0 < D := D_pos_of_paperDMin_lt h hD
  have hκtilde_nonneg : 0 ≤ κtilde := (lt_trans h.hκ0 h.hgap).le
  have hraw_nonneg :
      0 ≤ lowerBarrierRaw κ κtilde D x :=
    lowerBarrierRaw_nonneg_on_paper_region h hD hx
  have hDexp_le :
      D * Real.exp (-κtilde * x) ≤ Real.exp (-κ * x) := by
    unfold lowerBarrierRaw at hraw_nonneg
    linarith
  rw [lowerBarrierRaw_deriv]
  have htri :
      |(-κ * Real.exp (-κ * x)) +
          (D * κtilde * Real.exp (-κtilde * x))| ≤
        κ * Real.exp (-κ * x) +
          D * κtilde * Real.exp (-κtilde * x) := by
    calc
      |(-κ * Real.exp (-κ * x)) +
          (D * κtilde * Real.exp (-κtilde * x))|
          ≤ |(-κ * Real.exp (-κ * x))| +
              |D * κtilde * Real.exp (-κtilde * x)| := abs_add_le _ _
      _ = κ * Real.exp (-κ * x) +
              D * κtilde * Real.exp (-κtilde * x) := by
          rw [abs_of_nonpos
            (mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr h.hκ0.le) (Real.exp_pos _).le)]
          rw [abs_of_nonneg
            (mul_nonneg (mul_nonneg hDpos.le hκtilde_nonneg)
              (Real.exp_pos _).le)]
          ring
  have hsecond :
      D * κtilde * Real.exp (-κtilde * x) ≤
        κtilde * Real.exp (-κ * x) := by
    have hmul := mul_le_mul_of_nonneg_left hDexp_le hκtilde_nonneg
    nlinarith
  calc
    |(-κ * Real.exp (-κ * x)) +
        (D * κtilde * Real.exp (-κtilde * x))|
        ≤ κ * Real.exp (-κ * x) +
            D * κtilde * Real.exp (-κtilde * x) := htri
    _ ≤ κ * Real.exp (-κ * x) + κtilde * Real.exp (-κ * x) :=
        by
          have h := add_le_add_left hsecond (κ * Real.exp (-κ * x))
          simpa [add_comm, add_left_comm, add_assoc] using h
    _ = (κ + κtilde) * Real.exp (-κ * x) := by ring
/-- Scalar domination supplied by `D > D_min`; this is the last line of the
paper estimate and is independent of the elliptic bounds. -/
theorem paperDMin_margin_pos
    {χ M κ κtilde m gamma c D : ℝ}
    (hden : 0 < paperSpeedDenominator c κtilde)
    (hD : paperDMin χ M κ κtilde m gamma c < D) :
    0 < D * paperSpeedDenominator c κtilde - 1 -
      |χ| * paperSubsolutionK M κ κtilde m gamma := by
  dsimp [paperDMin] at hD
  have hlt :
      1 + |χ| * paperSubsolutionK M κ κtilde m gamma <
        D * paperSpeedDenominator c κtilde :=
    (div_lt_iff₀ hden).mp hD
  linarith
theorem paperDMin_margin_nonneg_exp
    {χ M κ κtilde m gamma c D x : ℝ}
    (hden : 0 < paperSpeedDenominator c κtilde)
    (hD : paperDMin χ M κ κtilde m gamma c < D) :
    0 ≤
      (D * paperSpeedDenominator c κtilde - 1 -
          |χ| * paperSubsolutionK M κ κtilde m gamma) *
        Real.exp (-κtilde * x) := by
  exact mul_nonneg (paperDMin_margin_pos hden hD).le (Real.exp_pos _).le
/-- Paper-operator expansion for the raw lower barrier.  The linear part is the
paper speed denominator; no frozen divergence operator is used here. -/
theorem paperWaveOperator_lowerBarrierRaw_eq_of_kappa_speed
    (p : CMParams) {c κ κtilde D : ℝ} (u : ℝ → ℝ) (x : ℝ)
    (hκ : κ ≠ 0) (hc : c = κ + κ⁻¹) :
    paperWaveOperator p c u (lowerBarrierRaw κ κtilde D) x =
      D * paperSpeedDenominator c κtilde * Real.exp (-κtilde * x)
        - p.χ * p.m * (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
          deriv (frozenElliptic p u) x * deriv (lowerBarrierRaw κ κtilde D) x
        + lowerBarrierRaw κ κtilde D x *
          (-p.χ * (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
              frozenElliptic p u x
            - ((lowerBarrierRaw κ κtilde D x) ^ p.α
              - p.χ * (lowerBarrierRaw κ κtilde D x) ^
                  (p.m + p.γ - 1))) := by
  unfold paperWaveOperator
  have hlin :
      iteratedDeriv 2 (lowerBarrierRaw κ κtilde D) x +
          c * deriv (lowerBarrierRaw κ κtilde D) x =
        D * paperSpeedDenominator c κtilde * Real.exp (-κtilde * x) -
          lowerBarrierRaw κ κtilde D x := by
    have h :=
      lowerBarrierRaw_linear_part_eq_speed_denominator (κ := κ)
        (κtilde := κtilde) (D := D) (c := c) (x := x) hκ hc
    simp [paperSpeedDenominator] at h ⊢
    linarith
  rw [hlin]
  ring
def paperLemma42BadTerm
    (p : CMParams) (u W : ℝ → ℝ) (x : ℝ) : ℝ :=
  W x * (W x) ^ p.α +
    |p.χ| *
      (p.m * (W x) ^ (p.m - 1) *
          |deriv (frozenElliptic p u) x| * |deriv W x| +
        W x * (W x) ^ (p.m + p.γ - 1))
/-- The remaining analytic estimate in Lemma 4.2: the logistic loss, the
`χ W^{m+γ}` loss, and the possible negative part of the derivative chemotaxis
term are bounded by the exact paper constant. -/
def PaperLemma42BadTermEstimate
    (p : CMParams) (_c κ κtilde M D : ℝ) : Prop :=
  ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
    ∀ x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D),
      paperLemma42BadTerm p u (lowerBarrierRaw κ κtilde D) x ≤
        (1 + |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ) *
          Real.exp (-κtilde * x)
def PaperLemma42LogisticEstimate
    (p : CMParams) (_c κ κtilde M D : ℝ) : Prop :=
  ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
    ∀ x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D),
      lowerBarrierRaw κ κtilde D x *
          (lowerBarrierRaw κ κtilde D x) ^ p.α ≤
        Real.exp (-κtilde * x)
def PaperLemma42KTermEstimate
    (p : CMParams) (_c κ κtilde M D : ℝ) : Prop :=
  ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
    ∀ x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D),
      p.m * (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
            |deriv (frozenElliptic p u) x| *
            |deriv (lowerBarrierRaw κ κtilde D) x| +
          lowerBarrierRaw κ κtilde D x *
            (lowerBarrierRaw κ κtilde D x) ^ (p.m + p.γ - 1) ≤
        paperSubsolutionK M κ κtilde p.m p.γ * Real.exp (-κtilde * x)
def paperEllipticVxBound (M κ gamma x : ℝ) : ℝ :=
  if gamma * κ = 1 then
    (M ^ gamma + 3 / 4) * Real.exp (-(1 / 2) * x)
  else if gamma * κ < 1 then
    (1 / (1 - gamma ^ 2 * κ ^ 2)) * Real.exp (-(gamma * κ) * x)
  else
    ((M ^ gamma * (κ ^ 2 * gamma ^ 2 - 1) + gamma * κ) /
        (κ ^ 2 * gamma ^ 2 - 1)) * Real.exp (-x)
def PaperLemma42EllipticVxEstimate
    (p : CMParams) (κ M : ℝ) : Prop :=
  ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
    ∀ x, 0 ≤ x →
      |deriv (frozenElliptic p u) x| ≤
        paperEllipticVxBound M κ p.γ x
def PaperLemma42EllipticVEstimate
    (p : CMParams) (κ M : ℝ) : Prop :=
  ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
    ∀ x, 0 ≤ x →
      frozenElliptic p u x ≤ paperEllipticVxBound M κ p.γ x
/-- The frozen elliptic source box used in the paper's lower-barrier
construction.  All coefficient bounds are uniform over the monotone wave trap;
the right-tail field is the paper's genuine three-case estimate (subcritical,
critical resonance, and supercritical), not a spurious single
`min (γ * κ) 1` exponential bound. -/
structure PaperFrozenEllipticSourceBox
    (p : CMParams) (κ M : ℝ) : Prop where
  value_nonneg : ∀ u : ℝ → ℝ, InMonotoneWaveTrapSet κ M u →
    ∀ x, 0 ≤ frozenElliptic p u x
  value_le : ∀ u : ℝ → ℝ, InMonotoneWaveTrapSet κ M u →
    ∀ x, frozenElliptic p u x ≤ M ^ p.γ
  deriv_abs_le : ∀ u : ℝ → ℝ, InMonotoneWaveTrapSet κ M u →
    ∀ x, |deriv (frozenElliptic p u) x| ≤ M ^ p.γ
  second_deriv_abs_le : ∀ u : ℝ → ℝ, InMonotoneWaveTrapSet κ M u →
    ∀ x, |deriv (deriv (frozenElliptic p u)) x| ≤ 2 * M ^ p.γ
  antitone : ∀ u : ℝ → ℝ, InMonotoneWaveTrapSet κ M u →
    Antitone (frozenElliptic p u)
  right_tail_value : PaperLemma42EllipticVEstimate p κ M
  right_tail_deriv : PaperLemma42EllipticVxEstimate p κ M
 lemma integral_exp_neg_mul_interval_eq
    {δ x : ℝ} (hδ : 0 < δ) :
    (∫ y in (0 : ℝ)..x, Real.exp (-δ * y)) =
      (1 - Real.exp (-δ * x)) / δ := by
  have hderiv :
      ∀ y ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun z : ℝ => -Real.exp (-δ * z) / δ)
          (Real.exp (-δ * y)) y := by
    intro y _hy
    have hbase : HasDerivAt (fun z : ℝ => Real.exp (-δ * z))
        ((-δ) * Real.exp (-δ * y)) y := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (((hasDerivAt_const y (-δ)).mul (hasDerivAt_id y)).exp)
    have hneg : HasDerivAt (fun z : ℝ => -Real.exp (-δ * z))
        (δ * Real.exp (-δ * y)) y := by
      have hsimpa := hbase.neg
      simp only [neg_mul, neg_neg] at hsimpa ⊢; exact hsimpa
    have hdiv := hneg.div_const δ
    simpa [ne_of_gt hδ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using hdiv
  have hint :
      IntervalIntegrable (fun y : ℝ => Real.exp (-δ * y)) volume
        (0 : ℝ) x :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h]
  field_simp [ne_of_gt hδ]
  norm_num
  ring
 lemma critical_linear_exp_bound {x : ℝ} (hx : 0 ≤ x) :
    1 / 2 * x * Real.exp (-x) + 1 / 4 * Real.exp (-x) ≤
      3 / 4 * Real.exp (-(1 / 2) * x) := by
  set t := x / 2 with ht
  have ht_nonneg : 0 ≤ t := by dsimp [t]; linarith
  have hx_eq : x = 2 * t := by dsimp [t]; ring
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := add_one_le_exp (1 : ℝ)
    norm_num at h
    exact h
  have htwo_exp_neg_one : 2 * Real.exp (-1) ≤ (1 : ℝ) := by
    calc
      2 * Real.exp (-1) ≤ Real.exp 1 * Real.exp (-1) :=
        mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le
      _ = 1 := by
        rw [← Real.exp_add]
        norm_num
  have ht_exp_half : t * Real.exp (-t) ≤ (1 / 2 : ℝ) := by
    have hmain := Real.mul_exp_neg_le_exp_neg_one t
    nlinarith
  have hexp_order : Real.exp (-x) ≤ Real.exp (-t) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hxterm :
      1 / 2 * x * Real.exp (-x) ≤ 1 / 2 * Real.exp (-t) := by
    have hfactor : t * Real.exp (-x) ≤ 1 / 2 * Real.exp (-t) := by
      have hrewrite : Real.exp (-x) = Real.exp (-t) * Real.exp (-t) := by
        rw [hx_eq]
        rw [show -(2 * t) = -t + -t by ring, Real.exp_add]
      rw [hrewrite]
      calc
        t * (Real.exp (-t) * Real.exp (-t)) =
            (t * Real.exp (-t)) * Real.exp (-t) := by ring
        _ ≤ (1 / 2) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right ht_exp_half (Real.exp_pos _).le
    calc
      1 / 2 * x * Real.exp (-x) = t * Real.exp (-x) := by
        rw [hx_eq]
        ring
      _ ≤ 1 / 2 * Real.exp (-t) := hfactor
  have hconst :
      1 / 4 * Real.exp (-x) ≤ 1 / 4 * Real.exp (-t) :=
    mul_le_mul_of_nonneg_left hexp_order (by norm_num)
  have hsum :
      1 / 2 * x * Real.exp (-x) + 1 / 4 * Real.exp (-x) ≤
        3 / 4 * Real.exp (-t) := by
    linarith
  convert hsum using 1
  congr 1
  dsimp [t]
  ring_nf
 theorem setIntegral_Ioi_exp_le_of_exp_le_general
    {a : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a)
    (hf_exp : ∀ y, f y ≤ Real.exp (-a * y))
    (x : ℝ)
    (hint : IntegrableOn (fun y => Real.exp (-1 * y) * f y) (Set.Ioi x)) :
    ∫ y in Set.Ioi x, Real.exp (-1 * y) * f y ≤
      Real.exp (-(1 + a) * x) / (1 + a) := by
  have h1pa : 0 < 1 + a := by linarith
  have hneg : -(1 + a) < (0 : ℝ) := by linarith
  have hint_exp :
      IntegrableOn (fun y => Real.exp (-(1 + a) * y)) (Set.Ioi x) :=
    integrableOn_exp_mul_Ioi hneg x
  calc
    ∫ y in Set.Ioi x, Real.exp (-1 * y) * f y
        ≤ ∫ y in Set.Ioi x, Real.exp (-(1 + a) * y) := by
          apply MeasureTheory.setIntegral_mono hint hint_exp
          intro y
          calc
            Real.exp (-1 * y) * f y
                ≤ Real.exp (-1 * y) * Real.exp (-a * y) :=
              mul_le_mul_of_nonneg_left (hf_exp y) (Real.exp_nonneg _)
            _ = Real.exp (-(1 + a) * y) := by
              rw [← Real.exp_add]
              congr 1
              ring
    _ = -Real.exp (-(1 + a) * x) / (-(1 + a)) :=
        integral_exp_mul_Ioi hneg x
    _ = Real.exp (-(1 + a) * x) / (1 + a) := by
        field_simp
 lemma supercritical_coeff_bound {a B : ℝ}
    (ha : 1 < a) (hB : 0 ≤ B) :
    1 / 2 * (B + 1 / (a - 1)) + 1 / 2 * (1 / (1 + a)) ≤
      B + a / (a ^ 2 - 1) := by
  have hm : 0 < a - 1 := by linarith
  have hp : 0 < 1 + a := by linarith
  have hden : 0 < a ^ 2 - 1 := by nlinarith
  have hfrac :
      1 / 2 * (1 / (a - 1)) + 1 / 2 * (1 / (1 + a)) =
        a / (a ^ 2 - 1) := by
    field_simp [ne_of_gt hm, ne_of_gt hp, ne_of_gt hden]
    ring
  calc
    1 / 2 * (B + 1 / (a - 1)) + 1 / 2 * (1 / (1 + a))
        = 1 / 2 * B +
            (1 / 2 * (1 / (a - 1)) + 1 / 2 * (1 / (1 + a))) := by
          ring
    _ = 1 / 2 * B + a / (a ^ 2 - 1) := by rw [hfrac]
    _ ≤ B + a / (a ^ 2 - 1) := by linarith
 theorem frozenElliptic_le_paperVxBound_subcritical
    {p : CMParams} {κ M : ℝ} {u : ℝ → ℝ}
    (hκ : 0 < κ) (hsub : p.γ * κ < 1)
    (hu : InWaveTrapSet κ M u) (x : ℝ) :
    frozenElliptic p u x ≤
      (1 / (1 - p.γ ^ 2 * κ ^ 2)) *
        Real.exp (-(p.γ * κ) * x) := by
  have hγ_nonneg : 0 ≤ p.γ := by linarith [p.hγ]
  have hγ_pos : 0 < p.γ := by linarith [p.hγ]
  have hγκ_pos : 0 < p.γ * κ := mul_pos hγ_pos hκ
  have hf_cub := rpow_cunif_bdd_of_nonneg p hu.cunif_bdd hu.nonneg
  rcases hf_cub.2 with ⟨B, hB⟩
  have hB_nonneg : 0 ≤ B :=
    le_trans (abs_nonneg ((u 0) ^ p.γ)) (hB 0)
  have hiu :
      Integrable
        (fun y => Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) *
          (u y) ^ p.γ) := by
    exact psi_kernel_mul_bounded_integrable
      (by norm_num : (0 : ℝ) < 1) hB_nonneg hB x
      hf_cub.1.aestronglyMeasurable
  have huexp :
      ∀ y, (u y) ^ p.γ ≤ Real.exp (-(p.γ * κ) * y) := by
    intro y
    calc
      (u y) ^ p.γ ≤ (Real.exp (-κ * y)) ^ p.γ :=
        Real.rpow_le_rpow (hu.nonneg y) (hu.le_exp y) hγ_nonneg
      _ = Real.exp (-(p.γ * κ) * y) := by
        rw [← Real.exp_mul]
        congr 1
        ring
  have hpsi :=
    Psi_le_exp_of_le hγκ_pos hsub huexp x hiu
  unfold frozenElliptic
  refine le_trans hpsi ?_
  have hden_eq : 1 - (p.γ * κ) ^ 2 = 1 - p.γ ^ 2 * κ ^ 2 := by ring
  rw [hden_eq]
 theorem frozenElliptic_le_paperVxBound_critical
    {p : CMParams} {κ M : ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hcrit : p.γ * κ = 1) (hM : 1 ≤ M)
    (hu : InWaveTrapSet κ M u) (hx : 0 ≤ x) :
    frozenElliptic p u x ≤
      (M ^ p.γ + 3 / 4) * Real.exp (-(1 / 2) * x) := by
  let f : ℝ → ℝ := fun y => (u y) ^ p.γ
  have hγ_nonneg : 0 ≤ p.γ := by linarith [p.hγ]
  have hMγ_nonneg : 0 ≤ M ^ p.γ :=
    Real.rpow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hM) p.γ
  have hf_nonneg : ∀ y, 0 ≤ f y := by
    intro y
    exact Real.rpow_nonneg (hu.nonneg y) p.γ
  have hfM : ∀ y, f y ≤ M ^ p.γ := by
    intro y
    dsimp [f]
    exact hu.rpow_le_M hγ_nonneg y
  have hfexp : ∀ y, f y ≤ Real.exp (-(p.γ * κ) * y) := by
    intro y
    dsimp [f]
    calc
      (u y) ^ p.γ ≤ (Real.exp (-κ * y)) ^ p.γ :=
        Real.rpow_le_rpow (hu.nonneg y) (hu.le_exp y) hγ_nonneg
      _ = Real.exp (-(p.γ * κ) * y) := by
        rw [← Real.exp_mul]
        congr 1
        ring
  have hf_cub := rpow_cunif_bdd_of_nonneg p hu.cunif_bdd hu.nonneg
  have hL_int : ∀ t : ℝ,
      IntegrableOn (fun y => Real.exp (1 * y) * f y) (Set.Iic t) := by
    intro t
    have hbase : IntegrableOn (fun y : ℝ => Real.exp (1 * y)) (Set.Iic t) :=
      integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) t
    have hdom : IntegrableOn
        (fun y : ℝ => Real.exp (1 * y) * M ^ p.γ) (Set.Iic t) := by
      have hsimpa := hbase.mul_const (M ^ p.γ)
      simp only [mul_comm, mul_one] at hsimpa ⊢; exact hsimpa
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hf_cub.1).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hf_nonneg y))]
      exact mul_le_mul_of_nonneg_left (hfM y) (Real.exp_nonneg _)
  have hR_int :
      IntegrableOn (fun y => Real.exp (-1 * y) * f y) (Set.Ioi x) := by
    have hdom :
        IntegrableOn (fun y : ℝ => Real.exp (-(1 + p.γ * κ) * y))
          (Set.Ioi x) :=
      integrableOn_exp_mul_Ioi (by linarith [hcrit] : -(1 + p.γ * κ) < (0 : ℝ)) x
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hf_cub.1).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hf_nonneg y))]
      calc
        Real.exp (-1 * y) * f y
            ≤ Real.exp (-1 * y) * Real.exp (-(p.γ * κ) * y) :=
          mul_le_mul_of_nonneg_left (hfexp y) (Real.exp_nonneg _)
        _ = Real.exp (-(1 + p.γ * κ) * y) := by
          rw [← Real.exp_add]
          congr 1
          ring
  set L := ∫ y in Set.Iic x, Real.exp (1 * y) * f y
  set L0 := ∫ y in Set.Iic (0 : ℝ), Real.exp (1 * y) * f y
  set I := ∫ y in (0 : ℝ)..x, Real.exp (1 * y) * f y
  set R := ∫ y in Set.Ioi x, Real.exp (-1 * y) * f y
  have hL0_bound : L0 ≤ M ^ p.γ := by
    dsimp [L0]
    have hdom0 : IntegrableOn
        (fun y : ℝ => Real.exp (1 * y) * M ^ p.γ) (Set.Iic (0 : ℝ)) := by
      have hbase : IntegrableOn (fun y : ℝ => Real.exp (1 * y)) (Set.Iic (0 : ℝ)) :=
        integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0
      have hsimpa := hbase.mul_const (M ^ p.γ)
      simp only [mul_comm, mul_one] at hsimpa ⊢; exact hsimpa
    calc
      ∫ y in Set.Iic (0 : ℝ), Real.exp (1 * y) * f y
          ≤ ∫ y in Set.Iic (0 : ℝ), Real.exp (1 * y) * M ^ p.γ := by
            apply MeasureTheory.setIntegral_mono (hL_int 0) hdom0
            intro y
            exact mul_le_mul_of_nonneg_left (hfM y) (Real.exp_nonneg _)
      _ = M ^ p.γ := by
        rw [MeasureTheory.integral_mul_const]
        rw [integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0]
        norm_num
  have hcont_I : Continuous (fun y => Real.exp (1 * y) * f y) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf_cub.1
  have hI_int :
      IntervalIntegrable (fun y => Real.exp (1 * y) * f y) volume
        (0 : ℝ) x :=
    hcont_I.intervalIntegrable _ _
  have hI_const :
      IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (0 : ℝ) x :=
    continuous_const.intervalIntegrable _ _
  have hI_bound : I ≤ x := by
    dsimp [I]
    calc
      ∫ y in (0 : ℝ)..x, Real.exp (1 * y) * f y
          ≤ ∫ _y in (0 : ℝ)..x, (1 : ℝ) := by
            apply intervalIntegral.integral_mono_on hx hI_int hI_const
            intro y _hy
            calc
              Real.exp (1 * y) * f y
                  ≤ Real.exp (1 * y) * Real.exp (-(p.γ * κ) * y) :=
                mul_le_mul_of_nonneg_left (hfexp y) (Real.exp_nonneg _)
              _ = 1 := by
                rw [hcrit]
                rw [← Real.exp_add]
                norm_num
      _ = x := by
        rw [intervalIntegral.integral_const]
        simp
  have hsplit := integral_Iic_sub_Iic
    (a := (0 : ℝ)) (b := x) (f := fun y => Real.exp (1 * y) * f y)
    (μ := volume) (hL_int 0) (hL_int x)
  have hL_eq : L = L0 + I := by
    dsimp [L, L0, I] at hsplit ⊢
    linarith
  have hL_bound : L ≤ M ^ p.γ + x := by
    rw [hL_eq]
    exact add_le_add hL0_bound hI_bound
  have hR_bound :
      R ≤ Real.exp (-2 * x) / 2 := by
    have h :=
      setIntegral_Ioi_exp_le_of_exp_le_general
        (by linarith [hcrit] : 0 < p.γ * κ) hfexp x hR_int
    dsimp [R] at h ⊢
    have hden : 1 + p.γ * κ = (2 : ℝ) := by linarith [hcrit]
    rw [hden] at h
    convert h using 1
  have hV :
      frozenElliptic p u x =
        1 / 2 * (Real.exp (-1 * x) * L + Real.exp (1 * x) * R) := by
    unfold frozenElliptic
    dsimp [L, R, f]
    exact Psi_kernel_splitting hf_cub hf_nonneg x
  have hLterm :
      Real.exp (-1 * x) * L ≤ Real.exp (-x) * (M ^ p.γ + x) := by
    convert mul_le_mul_of_nonneg_left hL_bound (Real.exp_nonneg _) using 1 <;> (try rfl)
    ring_nf
  have hRterm :
      Real.exp (1 * x) * R ≤ Real.exp (-x) / 2 := by
    calc
      Real.exp (1 * x) * R
          ≤ Real.exp (1 * x) * (Real.exp (-2 * x) / 2) :=
        mul_le_mul_of_nonneg_left hR_bound (Real.exp_nonneg _)
      _ = Real.exp (-x) / 2 := by
        calc
          Real.exp (1 * x) * (Real.exp (-2 * x) / 2) =
              (Real.exp (1 * x) * Real.exp (-2 * x)) / 2 := by ring
          _ = Real.exp (-x) / 2 := by
            congr 1
            rw [← Real.exp_add]
            congr 1
            ring
  have hpre :
      frozenElliptic p u x ≤
        1 / 2 * (Real.exp (-x) * (M ^ p.γ + x) + Real.exp (-x) / 2) := by
    rw [hV]
    exact mul_le_mul_of_nonneg_left (add_le_add hLterm hRterm) (by norm_num)
  have hMterm :
      1 / 2 * (M ^ p.γ) * Real.exp (-x) ≤
        (M ^ p.γ) * Real.exp (-(1 / 2) * x) := by
    have hexp_le : Real.exp (-x) ≤ Real.exp (-(1 / 2) * x) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hnonneg : 0 ≤ (M ^ p.γ) * Real.exp (-x) :=
      mul_nonneg hMγ_nonneg (Real.exp_nonneg _)
    calc
      1 / 2 * (M ^ p.γ) * Real.exp (-x)
          = (1 / 2) * ((M ^ p.γ) * Real.exp (-x)) := by ring
      _ ≤ 1 * ((M ^ p.γ) * Real.exp (-x)) :=
        mul_le_mul_of_nonneg_right (by norm_num) hnonneg
      _ = (M ^ p.γ) * Real.exp (-x) := by ring
      _ ≤ (M ^ p.γ) * Real.exp (-(1 / 2) * x) :=
        mul_le_mul_of_nonneg_left hexp_le hMγ_nonneg
  calc
    frozenElliptic p u x
        ≤ 1 / 2 * (Real.exp (-x) * (M ^ p.γ + x) + Real.exp (-x) / 2) :=
      hpre
    _ = 1 / 2 * (M ^ p.γ) * Real.exp (-x) +
          (1 / 2 * x * Real.exp (-x) + 1 / 4 * Real.exp (-x)) := by
      ring
    _ ≤ (M ^ p.γ) * Real.exp (-(1 / 2) * x) +
          3 / 4 * Real.exp (-(1 / 2) * x) :=
      add_le_add hMterm (critical_linear_exp_bound hx)
    _ = (M ^ p.γ + 3 / 4) * Real.exp (-(1 / 2) * x) := by
      ring
 theorem frozenElliptic_le_paperVxBound_supercritical
    {p : CMParams} {κ M : ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hsuper : 1 < p.γ * κ) (hM : 1 ≤ M)
    (hu : InWaveTrapSet κ M u) (hx : 0 ≤ x) :
    frozenElliptic p u x ≤
      ((M ^ p.γ * (κ ^ 2 * p.γ ^ 2 - 1) + p.γ * κ) /
          (κ ^ 2 * p.γ ^ 2 - 1)) * Real.exp (-x) := by
  let a : ℝ := p.γ * κ
  let f : ℝ → ℝ := fun y => (u y) ^ p.γ
  have ha : 1 < a := by dsimp [a]; exact hsuper
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hdelta_pos : 0 < a - 1 := by linarith
  have hden_pos : 0 < a ^ 2 - 1 := by nlinarith
  have hγ_nonneg : 0 ≤ p.γ := by linarith [p.hγ]
  have hMγ_nonneg : 0 ≤ M ^ p.γ :=
    Real.rpow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hM) p.γ
  have hf_nonneg : ∀ y, 0 ≤ f y := by
    intro y
    exact Real.rpow_nonneg (hu.nonneg y) p.γ
  have hfM : ∀ y, f y ≤ M ^ p.γ := by
    intro y
    dsimp [f]
    exact hu.rpow_le_M hγ_nonneg y
  have hfexp : ∀ y, f y ≤ Real.exp (-a * y) := by
    intro y
    dsimp [f, a]
    calc
      (u y) ^ p.γ ≤ (Real.exp (-κ * y)) ^ p.γ :=
        Real.rpow_le_rpow (hu.nonneg y) (hu.le_exp y) hγ_nonneg
      _ = Real.exp (-(p.γ * κ) * y) := by
        rw [← Real.exp_mul]
        congr 1
        ring
  have hf_cub := rpow_cunif_bdd_of_nonneg p hu.cunif_bdd hu.nonneg
  have hL_int : ∀ t : ℝ,
      IntegrableOn (fun y => Real.exp (1 * y) * f y) (Set.Iic t) := by
    intro t
    have hbase : IntegrableOn (fun y : ℝ => Real.exp (1 * y)) (Set.Iic t) :=
      integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) t
    have hdom : IntegrableOn
        (fun y : ℝ => Real.exp (1 * y) * M ^ p.γ) (Set.Iic t) := by
      have hsimpa := hbase.mul_const (M ^ p.γ)
      simp only [mul_comm, mul_one] at hsimpa ⊢; exact hsimpa
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hf_cub.1).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hf_nonneg y))]
      exact mul_le_mul_of_nonneg_left (hfM y) (Real.exp_nonneg _)
  have hR_int :
      IntegrableOn (fun y => Real.exp (-1 * y) * f y) (Set.Ioi x) := by
    have hdom :
        IntegrableOn (fun y : ℝ => Real.exp (-(1 + a) * y)) (Set.Ioi x) :=
      integrableOn_exp_mul_Ioi (by linarith : -(1 + a) < (0 : ℝ)) x
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hf_cub.1).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hf_nonneg y))]
      calc
        Real.exp (-1 * y) * f y
            ≤ Real.exp (-1 * y) * Real.exp (-a * y) :=
          mul_le_mul_of_nonneg_left (hfexp y) (Real.exp_nonneg _)
        _ = Real.exp (-(1 + a) * y) := by
          rw [← Real.exp_add]
          congr 1
          ring
  set L := ∫ y in Set.Iic x, Real.exp (1 * y) * f y
  set L0 := ∫ y in Set.Iic (0 : ℝ), Real.exp (1 * y) * f y
  set I := ∫ y in (0 : ℝ)..x, Real.exp (1 * y) * f y
  set R := ∫ y in Set.Ioi x, Real.exp (-1 * y) * f y
  have hL0_bound : L0 ≤ M ^ p.γ := by
    dsimp [L0]
    have hdom0 : IntegrableOn
        (fun y : ℝ => Real.exp (1 * y) * M ^ p.γ) (Set.Iic (0 : ℝ)) := by
      have hbase : IntegrableOn (fun y : ℝ => Real.exp (1 * y)) (Set.Iic (0 : ℝ)) :=
        integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0
      have hsimpa := hbase.mul_const (M ^ p.γ)
      simp only [mul_comm, mul_one] at hsimpa ⊢; exact hsimpa
    calc
      ∫ y in Set.Iic (0 : ℝ), Real.exp (1 * y) * f y
          ≤ ∫ y in Set.Iic (0 : ℝ), Real.exp (1 * y) * M ^ p.γ := by
            apply MeasureTheory.setIntegral_mono (hL_int 0) hdom0
            intro y
            exact mul_le_mul_of_nonneg_left (hfM y) (Real.exp_nonneg _)
      _ = M ^ p.γ := by
        rw [MeasureTheory.integral_mul_const]
        rw [integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0]
        norm_num
  have hcont_I : Continuous (fun y => Real.exp (1 * y) * f y) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf_cub.1
  have hI_int :
      IntervalIntegrable (fun y => Real.exp (1 * y) * f y) volume
        (0 : ℝ) x :=
    hcont_I.intervalIntegrable _ _
  have hI_exp_int :
      IntervalIntegrable (fun y : ℝ => Real.exp (-(a - 1) * y)) volume
        (0 : ℝ) x :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hI_bound : I ≤ 1 / (a - 1) := by
    dsimp [I]
    have hmono :
        ∫ y in (0 : ℝ)..x, Real.exp (1 * y) * f y
            ≤ ∫ y in (0 : ℝ)..x, Real.exp (-(a - 1) * y) := by
      apply intervalIntegral.integral_mono_on hx hI_int hI_exp_int
      intro y _hy
      calc
        Real.exp (1 * y) * f y
            ≤ Real.exp (1 * y) * Real.exp (-a * y) :=
          mul_le_mul_of_nonneg_left (hfexp y) (Real.exp_nonneg _)
        _ = Real.exp (-(a - 1) * y) := by
          rw [← Real.exp_add]
          congr 1
          ring
    calc
      ∫ y in (0 : ℝ)..x, Real.exp (1 * y) * f y
          ≤ ∫ y in (0 : ℝ)..x, Real.exp (-(a - 1) * y) := hmono
      _ = (1 - Real.exp (-(a - 1) * x)) / (a - 1) :=
        integral_exp_neg_mul_interval_eq hdelta_pos
      _ ≤ 1 / (a - 1) := by
        have hnum : 1 - Real.exp (-(a - 1) * x) ≤ (1 : ℝ) := by
          linarith [Real.exp_nonneg (-(a - 1) * x)]
        exact div_le_div_of_nonneg_right hnum hdelta_pos.le
  have hsplit := integral_Iic_sub_Iic
    (a := (0 : ℝ)) (b := x) (f := fun y => Real.exp (1 * y) * f y)
    (μ := volume) (hL_int 0) (hL_int x)
  have hL_eq : L = L0 + I := by
    dsimp [L, L0, I] at hsplit ⊢
    linarith
  have hL_bound : L ≤ M ^ p.γ + 1 / (a - 1) := by
    rw [hL_eq]
    exact add_le_add hL0_bound hI_bound
  have hR_bound :
      R ≤ Real.exp (-(1 + a) * x) / (1 + a) := by
    dsimp [R]
    exact setIntegral_Ioi_exp_le_of_exp_le_general ha_pos hfexp x hR_int
  have hV :
      frozenElliptic p u x =
        1 / 2 * (Real.exp (-1 * x) * L + Real.exp (1 * x) * R) := by
    unfold frozenElliptic
    dsimp [L, R, f]
    exact Psi_kernel_splitting hf_cub hf_nonneg x
  have hLterm :
      Real.exp (-1 * x) * L ≤
        Real.exp (-x) * (M ^ p.γ + 1 / (a - 1)) := by
    convert mul_le_mul_of_nonneg_left hL_bound (Real.exp_nonneg _) using 1 <;> (try rfl)
    ring_nf
  have hRterm :
      Real.exp (1 * x) * R ≤ Real.exp (-x) * (1 / (1 + a)) := by
    calc
      Real.exp (1 * x) * R
          ≤ Real.exp (1 * x) * (Real.exp (-(1 + a) * x) / (1 + a)) :=
        mul_le_mul_of_nonneg_left hR_bound (Real.exp_nonneg _)
      _ = Real.exp (-a * x) * (1 / (1 + a)) := by
        calc
          Real.exp (1 * x) * (Real.exp (-(1 + a) * x) / (1 + a)) =
              (Real.exp (1 * x) * Real.exp (-(1 + a) * x)) *
                (1 / (1 + a)) := by ring
          _ = Real.exp (-a * x) * (1 / (1 + a)) := by
            congr 1
            rw [← Real.exp_add]
            congr 1
            ring
      _ ≤ Real.exp (-x) * (1 / (1 + a)) := by
        have hexp_le : Real.exp (-a * x) ≤ Real.exp (-x) := by
          apply Real.exp_le_exp.mpr
          nlinarith
        exact mul_le_mul_of_nonneg_right hexp_le
          (by positivity : 0 ≤ (1 / (1 + a)))
  have hpre :
      frozenElliptic p u x ≤
        1 / 2 * (Real.exp (-x) * (M ^ p.γ + 1 / (a - 1)) +
          Real.exp (-x) * (1 / (1 + a))) := by
    rw [hV]
    exact mul_le_mul_of_nonneg_left (add_le_add hLterm hRterm) (by norm_num)
  have hcoeff :=
    supercritical_coeff_bound (a := a) (B := M ^ p.γ) ha hMγ_nonneg
  have hcoeff_exp :
      (1 / 2 * (M ^ p.γ + 1 / (a - 1)) + 1 / 2 * (1 / (1 + a))) *
          Real.exp (-x) ≤
        (M ^ p.γ + a / (a ^ 2 - 1)) * Real.exp (-x) :=
    mul_le_mul_of_nonneg_right hcoeff (Real.exp_nonneg _)
  have htarget_coeff :
      M ^ p.γ + a / (a ^ 2 - 1) =
        (M ^ p.γ * (κ ^ 2 * p.γ ^ 2 - 1) + p.γ * κ) /
          (κ ^ 2 * p.γ ^ 2 - 1) := by
    have hden_eq : a ^ 2 - 1 = κ ^ 2 * p.γ ^ 2 - 1 := by
      dsimp [a]
      ring
    rw [← hden_eq]
    field_simp [ne_of_gt hden_pos]
    ring
  calc
    frozenElliptic p u x
        ≤ 1 / 2 * (Real.exp (-x) * (M ^ p.γ + 1 / (a - 1)) +
          Real.exp (-x) * (1 / (1 + a))) := hpre
    _ = (1 / 2 * (M ^ p.γ + 1 / (a - 1)) + 1 / 2 * (1 / (1 + a))) *
          Real.exp (-x) := by
      ring
    _ ≤ (M ^ p.γ + a / (a ^ 2 - 1)) * Real.exp (-x) := hcoeff_exp
    _ = ((M ^ p.γ * (κ ^ 2 * p.γ ^ 2 - 1) + p.γ * κ) /
          (κ ^ 2 * p.γ ^ 2 - 1)) * Real.exp (-x) := by
      rw [htarget_coeff]
/-- The value tail uses only the geometric trap parameters.  In particular it
does not depend on the lower-barrier exponent, the chemotactic sign, or any
construction package. -/
theorem PaperLemma42EllipticVEstimate_of_trap_parameters
    {p : CMParams} {κ M : ℝ} (hκ : 0 < κ) (hM : 1 ≤ M) :
    PaperLemma42EllipticVEstimate p κ M := by
  intro u hu x hx
  by_cases hcrit : p.γ * κ = 1
  · rw [paperEllipticVxBound, if_pos hcrit]
    exact frozenElliptic_le_paperVxBound_critical hcrit hM hu hx
  · by_cases hsub : p.γ * κ < 1
    · rw [paperEllipticVxBound, if_neg hcrit, if_pos hsub]
      exact frozenElliptic_le_paperVxBound_subcritical hκ hsub hu x
    · have hsuper : 1 < p.γ * κ :=
        lt_of_le_of_ne (le_of_not_gt hsub) (Ne.symm hcrit)
      rw [paperEllipticVxBound, if_neg hcrit, if_neg hsub]
      exact frozenElliptic_le_paperVxBound_supercritical hsuper hM hu hx
/-- The derivative tail follows from the whole-line Green-kernel inequality
`|V'| ≤ V` and the value tail, again with no construction hypothesis. -/
theorem PaperLemma42EllipticVxEstimate_of_trap_parameters
    {p : CMParams} {κ M : ℝ} (hκ : 0 < κ) (hM : 1 ≤ M) :
    PaperLemma42EllipticVxEstimate p κ M := by
  intro u hu x hx
  exact le_trans
    (frozenElliptic_deriv_abs_le p hu.cunif_bdd hu.nonneg x)
    (PaperLemma42EllipticVEstimate_of_trap_parameters hκ hM u hu x hx)
/-- The paper's frozen elliptic source box is automatic on the monotone wave
trap.  The value, first-derivative, second-derivative, and monotonicity fields
come directly from the whole-line kernel/ODE identities; the final two fields
are the three-case right-tail estimates for the value and derivative. -/
theorem paperFrozenEllipticSourceBox_of_trap_parameters
    {p : CMParams} {κ M : ℝ} (hκ : 0 < κ) (hM : 1 ≤ M) :
    PaperFrozenEllipticSourceBox p κ M := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine
    { value_nonneg := ?_
      value_le := ?_
      deriv_abs_le := ?_
      second_deriv_abs_le := ?_
      antitone := ?_
      right_tail_value := PaperLemma42EllipticVEstimate_of_trap_parameters hκ hM
      right_tail_deriv := PaperLemma42EllipticVxEstimate_of_trap_parameters hκ hM }
  · intro u hu x
    exact frozenElliptic_nonneg p hu.nonneg x
  · intro u hu x
    exact frozenElliptic_le_rpow_of_inWaveTrapSet p hMpos hu.trap x
  · intro u hu x
    exact le_trans
      (frozenElliptic_deriv_abs_le p hu.trap.cunif_bdd hu.nonneg x)
      (frozenElliptic_le_rpow_of_inWaveTrapSet p hMpos hu.trap x)
  · intro u hu x
    rw [frozenElliptic_deriv_deriv_eq p hu.trap.cunif_bdd hu.nonneg x]
    have hV0 : 0 ≤ frozenElliptic p u x :=
      frozenElliptic_nonneg p hu.nonneg x
    have hV1 : frozenElliptic p u x ≤ M ^ p.γ :=
      frozenElliptic_le_rpow_of_inWaveTrapSet p hMpos hu.trap x
    have huγ0 : 0 ≤ (u x) ^ p.γ := Real.rpow_nonneg (hu.nonneg x) p.γ
    have huγ1 : (u x) ^ p.γ ≤ M ^ p.γ :=
      hu.trap.rpow_le_M (by linarith [p.hγ]) x
    calc
      |frozenElliptic p u x - (u x) ^ p.γ| ≤
          |frozenElliptic p u x| + |(u x) ^ p.γ| := abs_sub _ _
      _ = frozenElliptic p u x + (u x) ^ p.γ := by
        rw [abs_of_nonneg hV0, abs_of_nonneg huγ0]
      _ ≤ 2 * M ^ p.γ := by linarith
  · intro u hu
    exact frozenElliptic_antitone_of_monotone_trap p hu
/-- The source box under the paper's lower-barrier conditions, now only a thin
specialization of the parameter-free trap theorem above. -/
theorem paperFrozenEllipticSourceBox_of_conditions
    {p : CMParams} {c κ κtilde M : ℝ}
    (hcond : PaperLemma42ExactConditions p c κ κtilde M) :
    PaperFrozenEllipticSourceBox p κ M :=
  paperFrozenEllipticSourceBox_of_trap_parameters hcond.hκ0 hcond.hM
/-- The explicit whole-line resolvent is genuinely `C²` on every wave trap.
The second derivative is continuous by the resolvent ODE
`V'' = V - u^γ`; no extra elliptic regularity package is needed. -/
theorem frozenElliptic_contDiff_two_of_inWaveTrapSet
    (p : CMParams) {κ M : ℝ} {u : ℝ → ℝ}
    (hu : InWaveTrapSet κ M u) :
    ContDiff ℝ 2 (frozenElliptic p u) := by
  have hdiff : Differentiable ℝ (frozenElliptic p u) :=
    frozenElliptic_differentiable p hu.cunif_bdd hu.nonneg
  have hderivDiff : Differentiable ℝ (deriv (frozenElliptic p u)) :=
    fun x =>
      frozenElliptic_deriv_differentiableAt p hu.cunif_bdd hu.nonneg x
  have hsecondCont : Continuous (deriv (deriv (frozenElliptic p u))) := by
    have hsecondEq :
        deriv (deriv (frozenElliptic p u)) =
          fun x => frozenElliptic p u x - (u x) ^ p.γ := by
      funext x
      exact frozenElliptic_deriv_deriv_eq p hu.cunif_bdd hu.nonneg x
    rw [hsecondEq]
    exact
      (frozenElliptic_continuous p hu.cunif_bdd hu.nonneg).sub
        (hu.cunif_bdd.1.rpow_const
          (fun _ => Or.inr (by linarith [p.hγ] : 0 ≤ p.γ)))
  have hderivC1 : ContDiff ℝ 1 (deriv (frozenElliptic p u)) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hderivDiff, hsecondCont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hdiff, by simp, hderivC1⟩
/-- The automatic frozen-source box supplies every elliptic coefficient field
of Route A.  Thus the only scalar input to the derivative maximum principle is
the strict gap `paperCmono < lam`. -/
def paperStepWaveDerivativeStructuralData_of_frozenSourceBox
    {p : CMParams} {c lam Cmono κ M : ℝ} {u Z W : ℝ → ℝ}
    (hu : InMonotoneWaveTrapSet κ M u)
    (hbox : PaperFrozenEllipticSourceBox p κ M)
    (hχ : p.χ ≤ 0)
    (hsmall : (1 / lam) * Cmono < 1)
    (hCmono :
      paperCmono p (-p.χ) M (M ^ p.γ) (2 * M ^ p.γ) ≤ Cmono) :
    PaperStepWaveDerivativeStructuralData p c lam Cmono u Z W :=
  { hsmall := hsmall
    a := -p.χ
    M := M
    BV := M ^ p.γ
    BV2 := 2 * M ^ p.γ
    ha := rfl
    hχ := hχ
    V_reg := frozenElliptic_contDiff_two_of_inWaveTrapSet p hu.trap
    V_deriv_nonpos := fun _x => (hbox.antitone u hu).deriv_nonpos
    V_deriv_bound := hbox.deriv_abs_le u hu
    V_bound := fun x => by
      rw [abs_of_nonneg (hbox.value_nonneg u hu x)]
      exact hbox.value_le u hu x
    V2_bound := hbox.second_deriv_abs_le u hu
    Cmono_bound := hCmono }
theorem PaperLemma42LogisticEstimate_of_conditions
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hD_ge_one : 1 ≤ D) :
    PaperLemma42LogisticEstimate p c κ κtilde M D := by
  intro u hu x hx
  have hgap_pos : 0 < κtilde - κ := sub_pos.mpr hcond.hgap
  have hx_nonneg : 0 ≤ x := by
    exact le_trans
      (lowerBarrierXMinus_nonneg_of_one_le_D hgap_pos hD_ge_one) hx.le
  have hD_pos : 0 < D := D_pos_of_paperDMin_lt hcond hD
  have hW_pos :
      0 < lowerBarrierRaw κ κtilde D x :=
    lowerBarrierRaw_pos_of_xminus_lt hgap_pos hD_pos hx
  have hW_le_exp :
      lowerBarrierRaw κ κtilde D x ≤ Real.exp (-κ * x) :=
    lowerBarrierRaw_le_exp hD_pos.le
  have hα1_pos : 0 < p.α + 1 := by linarith [p.hα]
  have hpow :
      lowerBarrierRaw κ κtilde D x *
          (lowerBarrierRaw κ κtilde D x) ^ p.α =
        (lowerBarrierRaw κ κtilde D x) ^ (p.α + 1) := by
    calc
      lowerBarrierRaw κ κtilde D x *
          (lowerBarrierRaw κ κtilde D x) ^ p.α =
        (lowerBarrierRaw κ κtilde D x) ^ (1 : ℝ) *
          (lowerBarrierRaw κ κtilde D x) ^ p.α := by
          rw [Real.rpow_one]
      _ = (lowerBarrierRaw κ κtilde D x) ^ ((1 : ℝ) + p.α) := by
          rw [← Real.rpow_add hW_pos]
      _ = (lowerBarrierRaw κ κtilde D x) ^ (p.α + 1) := by
          congr 1
          ring
  rw [hpow]
  calc
    (lowerBarrierRaw κ κtilde D x) ^ (p.α + 1)
        ≤ (Real.exp (-κ * x)) ^ (p.α + 1) :=
      Real.rpow_le_rpow hW_pos.le hW_le_exp hα1_pos.le
    _ = Real.exp (-(p.α + 1) * κ * x) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    _ ≤ Real.exp (-κtilde * x) := by
      apply Real.exp_le_exp.mpr
      have hκtilde_le := hcond.kappaTilde_le_one_plus_alpha_mul_kappa
      nlinarith
theorem PaperLemma42KTermEstimate_of_ellipticVxEstimate
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hD_ge_one : 1 ≤ D)
    (hVx : PaperLemma42EllipticVxEstimate p κ M) :
    PaperLemma42KTermEstimate p c κ κtilde M D := by
  intro u hu x hx
  have hgap_pos : 0 < κtilde - κ := sub_pos.mpr hcond.hgap
  have hx_nonneg : 0 ≤ x := by
    exact le_trans
      (lowerBarrierXMinus_nonneg_of_one_le_D hgap_pos hD_ge_one) hx.le
  have hD_pos : 0 < D := D_pos_of_paperDMin_lt hcond hD
  have hW_pos :
      0 < lowerBarrierRaw κ κtilde D x :=
    lowerBarrierRaw_pos_of_xminus_lt hgap_pos hD_pos hx
  have hW_nonneg : 0 ≤ lowerBarrierRaw κ κtilde D x := hW_pos.le
  have hE_pos : 0 < Real.exp (-κ * x) := Real.exp_pos _
  have hE_nonneg : 0 ≤ Real.exp (-κ * x) := hE_pos.le
  have hEt_pos : 0 < Real.exp (-κtilde * x) := Real.exp_pos _
  have hEt_nonneg : 0 ≤ Real.exp (-κtilde * x) := hEt_pos.le
  have hW_le_exp :
      lowerBarrierRaw κ κtilde D x ≤ Real.exp (-κ * x) :=
    lowerBarrierRaw_le_exp hD_pos.le
  have hderiv_le :
      |deriv (lowerBarrierRaw κ κtilde D) x| ≤
        (κ + κtilde) * Real.exp (-κ * x) :=
    lowerBarrierRaw_deriv_abs_le_on_paper_region hcond hD hx
  have hVx_le := hVx u hu x hx_nonneg
  have hB_nonneg :
      0 ≤ paperEllipticVxBound M κ p.γ x :=
    le_trans (abs_nonneg _) hVx_le
  have hm_nonneg : 0 ≤ p.m := le_trans zero_le_one p.hm
  have hγ_nonneg : 0 ≤ p.γ := le_trans zero_le_one p.hγ
  have hκsum_nonneg : 0 ≤ κ + κtilde := by
    have hκtilde_pos : 0 < κtilde := lt_trans hcond.hκ0 hcond.hgap
    nlinarith [hcond.hκ0, hκtilde_pos]
  have hm1_nonneg : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hmγ_pos : 0 < p.m + p.γ := by linarith [p.hm, p.hγ]
  have hWm1_le :
      (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) ≤
        (Real.exp (-κ * x)) ^ (p.m - 1) :=
    Real.rpow_le_rpow hW_nonneg hW_le_exp hm1_nonneg
  have hterm1_base :
      p.m * (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
            |deriv (frozenElliptic p u) x| *
            |deriv (lowerBarrierRaw κ κtilde D) x| ≤
        p.m * (κ + κtilde) *
          paperEllipticVxBound M κ p.γ x *
          (Real.exp (-κ * x)) ^ p.m := by
    calc
      p.m * (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
            |deriv (frozenElliptic p u) x| *
            |deriv (lowerBarrierRaw κ κtilde D) x|
          ≤ p.m * (Real.exp (-κ * x)) ^ (p.m - 1) *
              paperEllipticVxBound M κ p.γ x *
              ((κ + κtilde) * Real.exp (-κ * x)) := by
            gcongr
      _ = p.m * (κ + κtilde) *
          paperEllipticVxBound M κ p.γ x *
          (Real.exp (-κ * x)) ^ p.m := by
            have hEmul :
                (Real.exp (-κ * x)) ^ (p.m - 1) *
                    Real.exp (-κ * x) =
                  (Real.exp (-κ * x)) ^ p.m := by
              calc
                (Real.exp (-κ * x)) ^ (p.m - 1) *
                    Real.exp (-κ * x) =
                  (Real.exp (-κ * x)) ^ (p.m - 1) *
                    (Real.exp (-κ * x)) ^ (1 : ℝ) := by
                    rw [Real.rpow_one]
                _ = (Real.exp (-κ * x)) ^ ((p.m - 1) + 1) := by
                    rw [← Real.rpow_add hE_pos]
                _ = (Real.exp (-κ * x)) ^ p.m := by
                    congr 1
                    ring
            calc
              p.m * (Real.exp (-κ * x)) ^ (p.m - 1) *
                    paperEllipticVxBound M κ p.γ x *
                    ((κ + κtilde) * Real.exp (-κ * x)) =
                p.m * (κ + κtilde) *
                    paperEllipticVxBound M κ p.γ x *
                    ((Real.exp (-κ * x)) ^ (p.m - 1) *
                      Real.exp (-κ * x)) := by
                    ring
              _ = p.m * (κ + κtilde) *
                    paperEllipticVxBound M κ p.γ x *
                    (Real.exp (-κ * x)) ^ p.m := by
                    rw [hEmul]
  have hterm2_base :
      lowerBarrierRaw κ κtilde D x *
          (lowerBarrierRaw κ κtilde D x) ^ (p.m + p.γ - 1) ≤
        Real.exp (-(p.m + p.γ) * κ * x) := by
    have hexp_nonneg : 0 ≤ p.m + p.γ - 1 := by linarith [p.hm, p.hγ]
    have hpow :
        lowerBarrierRaw κ κtilde D x *
            (lowerBarrierRaw κ κtilde D x) ^ (p.m + p.γ - 1) =
          (lowerBarrierRaw κ κtilde D x) ^ (p.m + p.γ) := by
      calc
        lowerBarrierRaw κ κtilde D x *
            (lowerBarrierRaw κ κtilde D x) ^ (p.m + p.γ - 1) =
          (lowerBarrierRaw κ κtilde D x) ^ (1 : ℝ) *
            (lowerBarrierRaw κ κtilde D x) ^ (p.m + p.γ - 1) := by
            rw [Real.rpow_one]
        _ = (lowerBarrierRaw κ κtilde D x) ^
            ((1 : ℝ) + (p.m + p.γ - 1)) := by
            rw [← Real.rpow_add hW_pos]
        _ = (lowerBarrierRaw κ κtilde D x) ^ (p.m + p.γ) := by
            congr 1
            ring
    rw [hpow]
    calc
      (lowerBarrierRaw κ κtilde D x) ^ (p.m + p.γ)
          ≤ (Real.exp (-κ * x)) ^ (p.m + p.γ) :=
        Real.rpow_le_rpow hW_nonneg hW_le_exp hmγ_pos.le
      _ = Real.exp (-(p.m + p.γ) * κ * x) := by
        rw [← Real.exp_mul]
        congr 1
        ring
  have hterm2 :
      lowerBarrierRaw κ κtilde D x *
          (lowerBarrierRaw κ κtilde D x) ^ (p.m + p.γ - 1) ≤
        Real.exp (-κtilde * x) := by
    refine le_trans hterm2_base ?_
    apply Real.exp_le_exp.mpr
    have hκtilde_le := hcond.kappaTilde_le_m_gamma_mul_kappa
    nlinarith
  have hEpow_m :
      (Real.exp (-κ * x)) ^ p.m = Real.exp (-(p.m * κ) * x) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  set A := p.m * (κ + κtilde) with hAdef
  have hA_nonneg : 0 ≤ A := by
    rw [hAdef]
    exact mul_nonneg hm_nonneg hκsum_nonneg
  by_cases hcrit : p.γ * κ = 1
  · set C := M ^ p.γ + 3 / 4 with hCdef
    have hC_nonneg : 0 ≤ C := by
      rw [hCdef]
      exact add_nonneg
        (Real.rpow_nonneg (le_trans zero_le_one hcond.hM) p.γ) (by norm_num)
    have hC_one : 1 ≤ C := by
      rw [hCdef]
      have hMγ : 1 ≤ M ^ p.γ :=
        Real.one_le_rpow hcond.hM (by linarith [p.hγ])
      linarith
    have hterm1 :
        p.m * (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
              |deriv (frozenElliptic p u) x| *
              |deriv (lowerBarrierRaw κ κtilde D) x| ≤
          A * C * Real.exp (-κtilde * x) := by
      rw [paperEllipticVxBound, if_pos hcrit] at hterm1_base
      refine le_trans hterm1_base ?_
      have hexp :
          (M ^ p.γ + 3 / 4) * Real.exp (-(1 / 2) * x) *
              (Real.exp (-κ * x)) ^ p.m =
            (M ^ p.γ + 3 / 4) *
              Real.exp (-(p.m * κ + 1 / 2) * x) := by
        calc
          (M ^ p.γ + 3 / 4) * Real.exp (-(1 / 2) * x) *
              (Real.exp (-κ * x)) ^ p.m =
            (M ^ p.γ + 3 / 4) *
              (Real.exp (-(1 / 2) * x) * Real.exp (-(p.m * κ) * x)) := by
              rw [hEpow_m]
              ring
          _ = (M ^ p.γ + 3 / 4) *
              Real.exp (-(p.m * κ + 1 / 2) * x) := by
              rw [← Real.exp_add]
              congr 1
              ring_nf
      have hexp_le :
          Real.exp (-(p.m * κ + 1 / 2) * x) ≤
            Real.exp (-κtilde * x) := by
        apply Real.exp_le_exp.mpr
        have hκtilde_le := hcond.kappaTilde_le_m_kappa_add_half
        nlinarith
      calc
        A * ((M ^ p.γ + 3 / 4) * Real.exp (-(1 / 2) * x)) *
            (Real.exp (-κ * x)) ^ p.m =
          A * C * Real.exp (-(p.m * κ + 1 / 2) * x) := by
            calc
              A * ((M ^ p.γ + 3 / 4) * Real.exp (-(1 / 2) * x)) *
                  (Real.exp (-κ * x)) ^ p.m =
                A * ((M ^ p.γ + 3 / 4) * Real.exp (-(1 / 2) * x) *
                  (Real.exp (-κ * x)) ^ p.m) := by ring
              _ = A * ((M ^ p.γ + 3 / 4) *
                    Real.exp (-(p.m * κ + 1 / 2) * x)) := by
                    rw [hexp]
              _ = A * C * Real.exp (-(p.m * κ + 1 / 2) * x) := by
                    rw [hCdef]
                    ring
        _ ≤ A * C * Real.exp (-κtilde * x) :=
            mul_le_mul_of_nonneg_left hexp_le
              (mul_nonneg hA_nonneg hC_nonneg)
    have hKcrit :
        paperSubsolutionK M κ κtilde p.m p.γ = (A + 1) * C := by
      rw [paperSubsolutionK_eq_critical hcrit, hAdef, hCdef]
      ring
    rw [hKcrit]
    calc
      p.m * (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
            |deriv (frozenElliptic p u) x| *
            |deriv (lowerBarrierRaw κ κtilde D) x| +
          lowerBarrierRaw κ κtilde D x *
            (lowerBarrierRaw κ κtilde D x) ^ (p.m + p.γ - 1)
          ≤ A * C * Real.exp (-κtilde * x) +
              Real.exp (-κtilde * x) := add_le_add hterm1 hterm2
      _ ≤ A * C * Real.exp (-κtilde * x) +
              C * Real.exp (-κtilde * x) := by
            have hmulC :
                Real.exp (-κtilde * x) ≤
                  C * Real.exp (-κtilde * x) :=
              by
                simpa [one_mul] using
                  mul_le_mul_of_nonneg_right hC_one hEt_nonneg
            linarith
      _ = (A + 1) * C * Real.exp (-κtilde * x) := by ring
  · by_cases hsub : p.γ * κ < 1
    · set C := 1 / (1 - p.γ ^ 2 * κ ^ 2) with hCdef
      have hγκ_pos : 0 < p.γ * κ :=
        mul_pos (by linarith [p.hγ]) hcond.hκ0
      have hden_pos : 0 < 1 - p.γ ^ 2 * κ ^ 2 := by nlinarith
      have hC_nonneg : 0 ≤ C := by
        rw [hCdef]
        exact (one_div_pos.mpr hden_pos).le
      have hC_one : 1 ≤ C := by
        rw [hCdef]
        have hden_le_one : 1 - p.γ ^ 2 * κ ^ 2 ≤ 1 := by nlinarith
        exact one_le_one_div hden_pos hden_le_one
      have hterm1 :
          p.m * (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
                |deriv (frozenElliptic p u) x| *
                |deriv (lowerBarrierRaw κ κtilde D) x| ≤
            A * C * Real.exp (-κtilde * x) := by
        rw [paperEllipticVxBound, if_neg hcrit, if_pos hsub] at hterm1_base
        refine le_trans hterm1_base ?_
        have hexp :
            (1 / (1 - p.γ ^ 2 * κ ^ 2)) *
                Real.exp (-(p.γ * κ) * x) *
                (Real.exp (-κ * x)) ^ p.m =
              (1 / (1 - p.γ ^ 2 * κ ^ 2)) *
                Real.exp (-(p.m + p.γ) * κ * x) := by
          calc
            (1 / (1 - p.γ ^ 2 * κ ^ 2)) *
                Real.exp (-(p.γ * κ) * x) *
                (Real.exp (-κ * x)) ^ p.m =
              (1 / (1 - p.γ ^ 2 * κ ^ 2)) *
                (Real.exp (-(p.γ * κ) * x) *
                  Real.exp (-(p.m * κ) * x)) := by
                rw [hEpow_m]
                ring
            _ = (1 / (1 - p.γ ^ 2 * κ ^ 2)) *
                Real.exp (-(p.m + p.γ) * κ * x) := by
                rw [← Real.exp_add]
                congr 1
                ring_nf
        have hexp_le :
            Real.exp (-(p.m + p.γ) * κ * x) ≤
              Real.exp (-κtilde * x) := by
          apply Real.exp_le_exp.mpr
          have hκtilde_le := hcond.kappaTilde_le_m_gamma_mul_kappa
          nlinarith
        calc
          A * (1 / (1 - p.γ ^ 2 * κ ^ 2) *
              Real.exp (-(p.γ * κ) * x)) *
              (Real.exp (-κ * x)) ^ p.m =
            A * C * Real.exp (-(p.m + p.γ) * κ * x) := by
              calc
                A * (1 / (1 - p.γ ^ 2 * κ ^ 2) *
                    Real.exp (-(p.γ * κ) * x)) *
                    (Real.exp (-κ * x)) ^ p.m =
                  A * (1 / (1 - p.γ ^ 2 * κ ^ 2) *
                    Real.exp (-(p.γ * κ) * x) *
                    (Real.exp (-κ * x)) ^ p.m) := by ring
                _ = A * (1 / (1 - p.γ ^ 2 * κ ^ 2) *
                    Real.exp (-(p.m + p.γ) * κ * x)) := by rw [hexp]
                _ = A * C * Real.exp (-(p.m + p.γ) * κ * x) := by
                    rw [hCdef]
                    ring
          _ ≤ A * C * Real.exp (-κtilde * x) :=
              mul_le_mul_of_nonneg_left hexp_le
                (mul_nonneg hA_nonneg hC_nonneg)
      have hKsub :
          paperSubsolutionK M κ κtilde p.m p.γ = (A + 1) * C := by
        rw [paperSubsolutionK_eq_subcritical hsub, hAdef, hCdef]
        ring
      rw [hKsub]
      calc
        p.m * (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
              |deriv (frozenElliptic p u) x| *
              |deriv (lowerBarrierRaw κ κtilde D) x| +
            lowerBarrierRaw κ κtilde D x *
              (lowerBarrierRaw κ κtilde D x) ^ (p.m + p.γ - 1)
            ≤ A * C * Real.exp (-κtilde * x) +
                Real.exp (-κtilde * x) := add_le_add hterm1 hterm2
        _ ≤ A * C * Real.exp (-κtilde * x) +
                C * Real.exp (-κtilde * x) := by
              have hmulC :
                  Real.exp (-κtilde * x) ≤
                    C * Real.exp (-κtilde * x) :=
                by
                  simpa [one_mul] using
                    mul_le_mul_of_nonneg_right hC_one hEt_nonneg
              linarith
        _ = (A + 1) * C * Real.exp (-κtilde * x) := by ring
    · have hsuper : 1 < p.γ * κ :=
        lt_of_le_of_ne (le_of_not_gt hsub) (Ne.symm hcrit)
      set C :=
        (M ^ p.γ * (κ ^ 2 * p.γ ^ 2 - 1) + p.γ * κ) /
          (κ ^ 2 * p.γ ^ 2 - 1) with hCdef
      have hden_pos : 0 < κ ^ 2 * p.γ ^ 2 - 1 := by
        have hγκ_nonneg : 0 ≤ p.γ * κ :=
          mul_nonneg hγ_nonneg hcond.hκ0.le
        have hs : 1 < (p.γ * κ) ^ 2 :=
          (one_lt_sq_iff₀ hγκ_nonneg).mpr hsuper
        have hsq : (p.γ * κ) ^ 2 = κ ^ 2 * p.γ ^ 2 := by ring
        rw [← hsq]
        exact sub_pos.mpr hs
      have hC_one : 1 ≤ C := by
        rw [hCdef]
        have hMγ : 1 ≤ M ^ p.γ :=
          Real.one_le_rpow hcond.hM hγ_nonneg
        rw [le_div_iff₀ hden_pos]
        have hden_le :
            1 * (κ ^ 2 * p.γ ^ 2 - 1) ≤
              M ^ p.γ * (κ ^ 2 * p.γ ^ 2 - 1) :=
          mul_le_mul_of_nonneg_right hMγ hden_pos.le
        have hγκ_nonneg : 0 ≤ p.γ * κ :=
          mul_nonneg hγ_nonneg hcond.hκ0.le
        exact le_trans hden_le (le_add_of_nonneg_right hγκ_nonneg)
      have hC_nonneg : 0 ≤ C := by
        exact le_trans (by norm_num : (0 : ℝ) ≤ 1) hC_one
      have hterm1 :
          p.m * (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
                |deriv (frozenElliptic p u) x| *
                |deriv (lowerBarrierRaw κ κtilde D) x| ≤
            A * C * Real.exp (-κtilde * x) := by
        rw [paperEllipticVxBound, if_neg hcrit, if_neg hsub] at hterm1_base
        refine le_trans hterm1_base ?_
        have hexp :
            ((M ^ p.γ * (κ ^ 2 * p.γ ^ 2 - 1) + p.γ * κ) /
                (κ ^ 2 * p.γ ^ 2 - 1)) *
                Real.exp (-x) * (Real.exp (-κ * x)) ^ p.m =
              ((M ^ p.γ * (κ ^ 2 * p.γ ^ 2 - 1) + p.γ * κ) /
                (κ ^ 2 * p.γ ^ 2 - 1)) *
                Real.exp (-(p.m * κ + 1) * x) := by
          calc
            ((M ^ p.γ * (κ ^ 2 * p.γ ^ 2 - 1) + p.γ * κ) /
                (κ ^ 2 * p.γ ^ 2 - 1)) *
                Real.exp (-x) * (Real.exp (-κ * x)) ^ p.m =
              ((M ^ p.γ * (κ ^ 2 * p.γ ^ 2 - 1) + p.γ * κ) /
                (κ ^ 2 * p.γ ^ 2 - 1)) *
                (Real.exp (-x) * Real.exp (-(p.m * κ) * x)) := by
                rw [hEpow_m]
                ring
            _ = ((M ^ p.γ * (κ ^ 2 * p.γ ^ 2 - 1) + p.γ * κ) /
                (κ ^ 2 * p.γ ^ 2 - 1)) *
                Real.exp (-(p.m * κ + 1) * x) := by
                rw [← Real.exp_add]
                congr 1
                ring_nf
        have hexp_le :
            Real.exp (-(p.m * κ + 1) * x) ≤
              Real.exp (-κtilde * x) := by
          apply Real.exp_le_exp.mpr
          have hκtilde_le := hcond.kappaTilde_le_m_kappa_add_half
          have hle : κtilde ≤ p.m * κ + 1 := by linarith
          have hmul := mul_le_mul_of_nonneg_right hle hx_nonneg
          linarith
        calc
          A * (((M ^ p.γ * (κ ^ 2 * p.γ ^ 2 - 1) + p.γ * κ) /
              (κ ^ 2 * p.γ ^ 2 - 1)) * Real.exp (-x)) *
              (Real.exp (-κ * x)) ^ p.m =
            A * C * Real.exp (-(p.m * κ + 1) * x) := by
              calc
                A * (((M ^ p.γ * (κ ^ 2 * p.γ ^ 2 - 1) + p.γ * κ) /
                    (κ ^ 2 * p.γ ^ 2 - 1)) * Real.exp (-x)) *
                    (Real.exp (-κ * x)) ^ p.m =
                  A * (((M ^ p.γ * (κ ^ 2 * p.γ ^ 2 - 1) + p.γ * κ) /
                    (κ ^ 2 * p.γ ^ 2 - 1)) * Real.exp (-x) *
                    (Real.exp (-κ * x)) ^ p.m) := by ring
                _ = A * (((M ^ p.γ * (κ ^ 2 * p.γ ^ 2 - 1) + p.γ * κ) /
                    (κ ^ 2 * p.γ ^ 2 - 1)) *
                    Real.exp (-(p.m * κ + 1) * x)) := by rw [hexp]
                _ = A * C * Real.exp (-(p.m * κ + 1) * x) := by
                    rw [hCdef]
                    ring
          _ ≤ A * C * Real.exp (-κtilde * x) :=
              mul_le_mul_of_nonneg_left hexp_le
                (mul_nonneg hA_nonneg hC_nonneg)
      have hKsuper :
          paperSubsolutionK M κ κtilde p.m p.γ = (A + 1) * C := by
        rw [paperSubsolutionK_eq_supercritical hsuper, hAdef, hCdef]
        ring_nf
      rw [hKsuper]
      calc
        p.m * (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
              |deriv (frozenElliptic p u) x| *
              |deriv (lowerBarrierRaw κ κtilde D) x| +
            lowerBarrierRaw κ κtilde D x *
              (lowerBarrierRaw κ κtilde D x) ^ (p.m + p.γ - 1)
            ≤ A * C * Real.exp (-κtilde * x) +
                Real.exp (-κtilde * x) := add_le_add hterm1 hterm2
        _ ≤ A * C * Real.exp (-κtilde * x) +
                C * Real.exp (-κtilde * x) := by
              have hmulC :
                  Real.exp (-κtilde * x) ≤
                    C * Real.exp (-κtilde * x) :=
                by
                  simpa [one_mul] using
                    mul_le_mul_of_nonneg_right hC_one hEt_nonneg
              linarith
        _ = (A + 1) * C * Real.exp (-κtilde * x) := by ring
theorem PaperLemma42KTermEstimate_of_conditions
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hD_ge_one : 1 ≤ D) :
    PaperLemma42KTermEstimate p c κ κtilde M D :=
  PaperLemma42KTermEstimate_of_ellipticVxEstimate hcond hD hD_ge_one
    (paperFrozenEllipticSourceBox_of_conditions hcond).right_tail_deriv
theorem PaperLemma42BadTermEstimate_of_components
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hlog : PaperLemma42LogisticEstimate p c κ κtilde M D)
    (hK : PaperLemma42KTermEstimate p c κ κtilde M D) :
    PaperLemma42BadTermEstimate p c κ κtilde M D := by
  intro u hu x hx
  have hlog_x := hlog u hu x hx
  have hK_x := hK u hu x hx
  have hχK := mul_le_mul_of_nonneg_left hK_x (abs_nonneg p.χ)
  calc
    paperLemma42BadTerm p u (lowerBarrierRaw κ κtilde D) x
        ≤ Real.exp (-κtilde * x) +
            |p.χ| *
              (paperSubsolutionK M κ κtilde p.m p.γ *
                Real.exp (-κtilde * x)) := by
          dsimp [paperLemma42BadTerm]
          exact add_le_add hlog_x hχK
    _ = (1 + |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ) *
          Real.exp (-κtilde * x) := by
        ring
/-- The formal pointwise estimate supplied once the paper's `V,V_x` bounds
(4.7)-(4.8) discharge the bad-term estimate. -/
def PaperLemma42PointwiseEstimate
    (p : CMParams) (c κ κtilde M D : ℝ) : Prop :=
  ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
    ∀ x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D),
      (D * paperSpeedDenominator c κtilde - 1 -
          |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ) *
        Real.exp (-κtilde * x) ≤
          paperWaveOperator p c u (lowerBarrierRaw κ κtilde D) x
theorem PaperLemma42PointwiseEstimate_of_badTermEstimate
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hbad : PaperLemma42BadTermEstimate p c κ κtilde M D) :
    PaperLemma42PointwiseEstimate p c κ κtilde M D := by
  intro u hu x hx
  set W : ℝ → ℝ := lowerBarrierRaw κ κtilde D with hWdef
  set V : ℝ → ℝ := frozenElliptic p u with hVdef
  set lin : ℝ := D * paperSpeedDenominator c κtilde * Real.exp (-κtilde * x)
  set chem : ℝ := -p.χ * p.m * (W x) ^ (p.m - 1) * deriv V x * deriv W x
  set good : ℝ := W x * (-p.χ * (W x) ^ (p.m - 1) * V x)
  set logistic : ℝ := W x * (W x) ^ p.α
  set derivBad : ℝ :=
    |p.χ| * (p.m * (W x) ^ (p.m - 1) * |deriv V x| * |deriv W x|)
  set gammaBad : ℝ := |p.χ| * (W x * (W x) ^ (p.m + p.γ - 1))
  have hW_nonneg : 0 ≤ W x := by
    rw [hWdef]
    exact lowerBarrierRaw_nonneg_on_paper_region hcond hD hx
  have hWpow_nonneg : 0 ≤ (W x) ^ (p.m - 1) :=
    Real.rpow_nonneg hW_nonneg _
  have hV_nonneg : 0 ≤ V x := by
    rw [hVdef]
    exact frozenElliptic_nonneg p hu.nonneg x
  have hminus_chi : -p.χ = |p.χ| := by
    rw [abs_of_nonpos hcond.hχ]
  have hchi : p.χ = -|p.χ| := by
    linarith
  have hcoef_nonneg :
      0 ≤ |p.χ| * (p.m * (W x) ^ (p.m - 1)) := by
    exact mul_nonneg (abs_nonneg p.χ)
      (mul_nonneg (le_trans zero_le_one p.hm) hWpow_nonneg)
  have hprod_lower :
      -(|deriv V x| * |deriv W x|) ≤ deriv V x * deriv W x := by
    have h := neg_abs_le (deriv V x * deriv W x)
    rwa [abs_mul] at h
  have hchem_lower : -derivBad ≤ chem := by
    have hmul := mul_le_mul_of_nonneg_left hprod_lower hcoef_nonneg
    dsimp [derivBad, chem] at hmul ⊢
    rw [hminus_chi]
    linarith
  have hgood_nonneg : 0 ≤ good := by
    dsimp [good]
    exact mul_nonneg hW_nonneg
      (mul_nonneg (mul_nonneg (neg_nonneg.mpr hcond.hχ) hWpow_nonneg)
        hV_nonneg)
  have hop :
      paperWaveOperator p c u W x =
        lin + chem + good - logistic - gammaBad := by
    rw [hWdef]
    rw [paperWaveOperator_lowerBarrierRaw_eq_of_kappa_speed p u x
      (ne_of_gt hcond.hκ0) hcond.hc]
    dsimp [lin, chem, good, logistic, gammaBad]
    rw [hVdef, hWdef]
    rw [hminus_chi, hchi]
    simp [abs_of_nonneg (abs_nonneg p.χ)]
    ring_nf
  have hbad_eq :
      paperLemma42BadTerm p u W x = logistic + derivBad + gammaBad := by
    dsimp [paperLemma42BadTerm, logistic, derivBad, gammaBad]
    rw [hVdef]
    ring
  have hop_lower :
      lin - paperLemma42BadTerm p u W x ≤ paperWaveOperator p c u W x := by
    rw [hbad_eq, hop]
    nlinarith [hchem_lower, hgood_nonneg]
  have hbad_x := hbad u hu x hx
  rw [← hWdef] at hbad_x
  have hleft :
      (D * paperSpeedDenominator c κtilde - 1 -
          |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ) *
          Real.exp (-κtilde * x) =
        lin -
          (1 + |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ) *
            Real.exp (-κtilde * x) := by
    dsimp [lin]
    ring
  rw [hleft]
  exact le_trans (sub_le_sub_left hbad_x lin) hop_lower
theorem PaperLemma_4_2_paperWaveOperator_from_pointwise_estimate
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hpoint : PaperLemma42PointwiseEstimate p c κ κtilde M D)
    (u : ℝ → ℝ) (hu : InWaveTrapSet κ M u) :
    IsPaperFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
      (Set.Ioi (lowerBarrierXMinus κ κtilde D)) := by
  intro x hx
  exact le_trans
    (paperDMin_margin_nonneg_exp (χ := p.χ) (M := M) (κ := κ)
      (κtilde := κtilde) (m := p.m) (gamma := p.γ) (c := c) (D := D)
      (x := x) hcond.den_pos hD)
    (hpoint u hu x hx)
theorem PaperLemma_4_2_paperWaveOperator_from_components
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hlog : PaperLemma42LogisticEstimate p c κ κtilde M D)
    (hK : PaperLemma42KTermEstimate p c κ κtilde M D)
    (u : ℝ → ℝ) (hu : InWaveTrapSet κ M u) :
    IsPaperFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
      (Set.Ioi (lowerBarrierXMinus κ κtilde D)) := by
  exact PaperLemma_4_2_paperWaveOperator_from_pointwise_estimate hcond hD
    (PaperLemma42PointwiseEstimate_of_badTermEstimate hcond hD
      (PaperLemma42BadTermEstimate_of_components hlog hK))
    u hu
theorem PaperLemma_4_2_paperWaveOperator_of_conditions
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hD_ge_one : 1 ≤ D)
    (u : ℝ → ℝ) (hu : InWaveTrapSet κ M u) :
    IsPaperFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
      (Set.Ioi (lowerBarrierXMinus κ κtilde D)) :=
  PaperLemma_4_2_paperWaveOperator_from_components hcond hD
    (PaperLemma42LogisticEstimate_of_conditions hcond hD hD_ge_one)
    (PaperLemma42KTermEstimate_of_conditions hcond hD hD_ge_one)
    u hu
/-- The exact positive-sensitivity hypotheses used by the paper lower-barrier
estimate and lower-pinned Rothe close. -/
structure PositivePaperLemma42ExactConditions
    (p : CMParams) (c κ κtilde M : ℝ) : Prop where
  hκ0 : 0 < κ
  hκ1 : κ < 1
  hgap : κ < κtilde
  hrange : κtilde ≤ min ((1 + p.α) * κ) (min (p.m * κ + 1 / 2) 1)
  hM : 1 ≤ M
  hc : c = κ + κ⁻¹
  hχ_nonneg : 0 ≤ p.χ
  hχ_small : p.χ < min (1 / 2 : ℝ) (chiStar p)
  hα_eq : p.α = p.m + p.γ - 1
def PaperLemma42PositiveKTermEstimate
    (p : CMParams) (_c κ κtilde M D : ℝ) : Prop :=
  ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
    ∀ x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D),
      p.m * (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
            |deriv (frozenElliptic p u) x| *
            |deriv (lowerBarrierRaw κ κtilde D) x| +
          lowerBarrierRaw κ κtilde D x *
            (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
            frozenElliptic p u x ≤
        paperSubsolutionK M κ κtilde p.m p.γ * Real.exp (-κtilde * x)
def paperLemma42PositiveBadTerm
    (p : CMParams) (u W : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - |p.χ|) * (W x * (W x) ^ p.α) +
    |p.χ| *
      (p.m * (W x) ^ (p.m - 1) *
          |deriv (frozenElliptic p u) x| * |deriv W x| +
        W x * (W x) ^ (p.m - 1) * frozenElliptic p u x)
def PaperLemma42PositiveBadTermEstimate
    (p : CMParams) (_c κ κtilde M D : ℝ) : Prop :=
  ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
    ∀ x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D),
      paperLemma42PositiveBadTerm p u (lowerBarrierRaw κ κtilde D) x ≤
        (1 + |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ) *
          Real.exp (-κtilde * x)
def PaperLemma42PositivePointwiseEstimate
    (p : CMParams) (c κ κtilde M D : ℝ) : Prop :=
  ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
    ∀ x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D),
      (D * paperSpeedDenominator c κtilde - 1 -
          |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ) *
        Real.exp (-κtilde * x) ≤
          paperWaveOperator p c u (lowerBarrierRaw κ κtilde D) x
end Chemotaxis.Paper1
end
end



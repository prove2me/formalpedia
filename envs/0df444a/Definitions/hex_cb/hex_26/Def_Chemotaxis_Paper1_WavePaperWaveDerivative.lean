-- Prove2me | Definitions.hex_cb.hex_26.Def_Chemotaxis_Paper1_WavePaperWaveDerivative
-- name    : Chemotaxis_Paper1_WavePaperWaveDerivative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:14:55.72313+00:00
-- url     : https://prove2.me/theorems/cb26f74b-41f8-51a3-94b2-69b6d503fb13
-- title:
--   Differentiated implicit wave steps and nonincreasing profiles
-- statement:
--   For $\lambda>0$, the Green resolvent data give the whole-line implicit equation for the wave operator $\mathcal A_u$ with frozen elliptic field. If $W$ and $\mathcal A_u(W)$ are differentiable, the equation gives the corresponding identity for the slope.
--   $$
--   W-\lambda^{-1}\mathcal A_u(W)=Z,\qquad W'-\lambda^{-1}\bigl(\mathcal A_u(W)\bigr)'=Z'.
--   $$
--   The Green data also supply basic regularity and a uniform first-derivative bound. With $a=-\chi$, the coefficient used to bound the differentiated operator is $C=L_{\alpha,M}+amM^{m-1}B_2+amM^{m-1}B_0$, where $L_{\alpha,M}$ is the reaction Lipschitz bound and $B_2$ and $B_0$ are elliptic bounds for the second derivative and the field itself. Auxiliary facts identify the differentiated operator at a point and show that a positive slope of a differentiable profile taking values in $[0,M]$ can occur only where the profile is positive. The estimates at approximate positive maxima allow errors in the slope derivative, its second derivative, and the transport term. The structural form of those estimates uses $\chi\le0$.
--
--   The differentiated maximum principle uses a globally bounded slope and the strict gap $\lambda^{-1}C<1$ to obtain $W'\le0$ from the differentiated step with nonpositive previous slope and the stated quasi-monotonicity bounds. Under the structural step hypotheses, the application to a $C^3$ profile with differentiable wave-operator image gives $W(x)\ge W(y)$ whenever $x\le y$. Neither derivative limit at infinity is required. The structural data for the raw step do not themselves require $C^3$ regularity or include the differentiated equation.
-- source:
--   Chemotaxis/Paper1/WavePaperWaveDerivative.lean, lines 40-596, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_59.hex_6e.Def_Chemotaxis_Paper1_WaveApproxMaximum
import Definitions.hex_51.hex_00.Def_Chemotaxis_Paper1_WavePaperRotheConstruction
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Set Real ContinuousLinearMap
open scoped Convolution
noncomputable section
namespace Chemotaxis.Paper1
/-- Route-A Step B: once the existing paper Green fixed-source layer provides a
`PaperStepAnalyticCore`, the paper-expanded implicit step equation follows from
the committed Green resolvent identity. -/
theorem smooth_paperStep_step_op_of_core
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam)
    (hc : PaperStepAnalyticCore p c lam M κ Λ u Z W) :
    ∀ x, paperImplicitStepOp p c (1 / lam) u W x = Z x := by
  exact paperStep_step_op (c := c) (lam := lam) hlam
    (paperStepAnalytic_of_core hlam hc)
/-- Differentiate the paper implicit-step identity.

This is the wiring lemma that turns the Green fixed-step equation
`W - (1 / lam) A(W) = Z` into the differentiated equation consumed by the
Route-A maximum principle. -/
theorem paperStep_stepDeriv_of_implicit
    {p : CMParams} {c lam : ℝ} {u Z W : ℝ → ℝ}
    (hstep : ∀ x, paperImplicitStepOp p c (1 / lam) u W x = Z x)
    (hWdiff : Differentiable ℝ W)
    (hAdiff : Differentiable ℝ (fun y => paperWaveOperator p c u W y)) :
    ∀ x,
      deriv W x - (1 / lam) *
          deriv (fun y => paperWaveOperator p c u W y) x = deriv Z x := by
  intro x
  let A : ℝ → ℝ := fun y => paperWaveOperator p c u W y
  have hfun : (fun y => W y - (1 / lam) * A y) = Z := by
    funext y
    simpa [paperImplicitStepOp_apply, A] using hstep y
  have hleft :
      deriv (fun y => W y - (1 / lam) * A y) x =
        deriv W x - (1 / lam) * deriv A x := by
    have hW' : HasDerivAt W (deriv W x) x := (hWdiff x).hasDerivAt
    have hA' : HasDerivAt (fun y => (1 / lam) * A y)
        ((1 / lam) * deriv A x) x :=
      (hAdiff x).hasDerivAt.const_mul (1 / lam)
    exact (hW'.sub hA').deriv
  calc
    deriv W x - (1 / lam) * deriv (fun y => paperWaveOperator p c u W y) x
        = deriv W x - (1 / lam) * deriv A x := rfl
    _ = deriv (fun y => W y - (1 / lam) * A y) x := hleft.symm
    _ = deriv Z x := by rw [hfun]
/-- Analytic regularity and the `C¹` bound supplied by the existing paper
Green layer.  Higher smoothness for a smooth fixed source is handled upstream;
Route A only needs this bridge to avoid using the older sliding monotonicity
wrappers. -/
theorem smooth_paperStep_basic_regular_of_core
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam)
    (hc : PaperStepAnalyticCore p c lam M κ Λ u Z W) :
    Continuous W ∧ Differentiable ℝ W ∧ ∀ x, |deriv W x| ≤ Λ := by
  let ha := paperStepAnalytic_of_core (c := c) (lam := lam) hlam hc
  exact ⟨paperStep_cont (c := c) (lam := lam) hlam ha,
    paperStep_diff (c := c) (lam := lam) hlam ha,
    paperStep_deriv_le (c := c) (lam := lam) hlam ha⟩
/-- The coefficient used in the Route-A quasi-monotone estimate.  This is the
expanded form of
`reactionLip(α,M) + a*m*M^(m-1)*(BV2+BV)`, split so Lean's linear arithmetic can
consume the two elliptic bounds separately. -/
def paperCmono (p : CMParams) (a M BV BV2 : ℝ) : ℝ :=
  reactionLip p.α M
    + a * p.m * M ^ (p.m - 1) * BV2
    + a * p.m * M ^ (p.m - 1) * BV
theorem paperWaveOperator_hasDerivAt_of_profile_derivatives
    {p : CMParams} {c a : ℝ} {u W : ℝ → ℝ} {x₀ : ℝ}
    (ha : a = -p.χ)
    (hW0 : HasDerivAt W (deriv W x₀) x₀)
    (hW1 : HasDerivAt (deriv W) (deriv (deriv W) x₀) x₀)
    (hW2 : HasDerivAt (iteratedDeriv 2 W) (deriv (deriv (deriv W)) x₀) x₀)
    (hV0 : HasDerivAt (frozenElliptic p u) (deriv (frozenElliptic p u) x₀) x₀)
    (hV1 : HasDerivAt (deriv (frozenElliptic p u))
      (deriv (deriv (frozenElliptic p u)) x₀) x₀)
    (hWpos : 0 < W x₀) :
    HasDerivAt (fun x => paperWaveOperator p c u W x)
      (deriv (deriv (deriv W)) x₀ + c * deriv (deriv W) x₀
        + a * p.m * (p.m - 1) * (W x₀) ^ (p.m - 2) * (deriv W x₀)^2 *
            deriv (frozenElliptic p u) x₀
        + a * p.m * (W x₀) ^ (p.m - 1) * deriv (frozenElliptic p u) x₀ *
            deriv (deriv W) x₀
        + a * (W x₀) ^ p.m * deriv (frozenElliptic p u) x₀
        - a * (p.m + p.γ) * (W x₀) ^ (p.m + p.γ - 1) * deriv W x₀
        + ((1 - (W x₀) ^ p.α - p.α * (W x₀ * (W x₀) ^ (p.α - 1)))
            + a * p.m * (W x₀) ^ (p.m - 1) *
                deriv (deriv (frozenElliptic p u)) x₀
            + a * p.m * (W x₀) ^ (p.m - 1) * frozenElliptic p u x₀) *
              deriv W x₀)
      x₀ := by
  let V := frozenElliptic p u
  have hpow_m1 := hW0.rpow_const (p := p.m - 1) (Or.inl hWpos.ne')
  have hpow_m := hW0.rpow_const (p := p.m) (Or.inl hWpos.ne')
  have hpow_mγ := hW0.rpow_const (p := p.m + p.γ) (Or.inl hWpos.ne')
  have hlin := hW2.fun_add (hW1.const_mul c)
  have hchem_core := (hpow_m1.fun_mul hV1).fun_mul hW1
  have hchem := hchem_core.const_mul (a * p.m)
  have hrxn : HasDerivAt (fun x => reactionFun p.α (W x))
      ((1 - (W x₀) ^ p.α - p.α * (W x₀ * (W x₀) ^ (p.α - 1))) *
        deriv W x₀) x₀ := by
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      (reactionFun_hasDerivAt p.α p.hα (W x₀)).comp x₀ hW0
  have hVterm_core := hpow_m.fun_mul hV0
  have hVterm := hVterm_core.const_mul a
  have hdiag := hpow_mγ.const_mul (-a)
  have htotal := ((((hlin.fun_add hchem).fun_add hrxn).fun_add hVterm).fun_add hdiag)
  have hWpos_ev : ∀ᶠ x in 𝓝 x₀, 0 < W x :=
    hW0.continuousAt.eventually (lt_mem_nhds hWpos)
  have heq : (fun x => paperWaveOperator p c u W x) =ᶠ[𝓝 x₀]
      (fun x => (((iteratedDeriv 2 W x + c * deriv W x)
        + a * p.m * ((W x) ^ (p.m - 1) * deriv V x * deriv W x))
        + reactionFun p.α (W x))
        + a * ((W x) ^ p.m * V x)
        + (-a) * (W x) ^ (p.m + p.γ)) := by
    filter_upwards [hWpos_ev] with x hxpos
    have hm_id : (W x) ^ (p.m - 1) * W x = (W x) ^ p.m := by
      rw [mul_comm]
      exact mul_rpow_sub_one p.m p.hm hxpos.le
    have hmg : 1 ≤ p.m + p.γ := by linarith [p.hm, p.hγ]
    have hmg_id : W x * (W x) ^ (p.m + p.γ - 1) = (W x) ^ (p.m + p.γ) :=
      mul_rpow_sub_one (p.m + p.γ) hmg hxpos.le
    unfold paperWaveOperator reactionFun
    simp only [V]
    rw [ha, ← hm_id, ← hmg_id]
    ring
  convert htotal.congr_of_eventuallyEq heq using 1 <;> (try rfl)
  · ring_nf
 theorem paperWaveOperator_posMax_value_pos
    {W : ℝ → ℝ} {M x₀ : ℝ}
    (hWrange : ∀ x, W x ∈ Set.Icc (0 : ℝ) M)
    (hqpos : 0 < deriv W x₀) :
    0 < W x₀ := by
  have hx0_nonneg : 0 ≤ W x₀ := (hWrange x₀).1
  by_contra hnot
  have hx0_zero : W x₀ = 0 := le_antisymm (le_of_not_gt hnot) hx0_nonneg
  have hmin_on : IsMinOn W Set.univ x₀ := by
    intro y _
    have hy_nonneg : 0 ≤ W y := (hWrange y).1
    rw [hx0_zero]
    exact hy_nonneg
  have hmin : IsLocalMin W x₀ := hmin_on.isLocalMin univ_mem
  have hzero : deriv W x₀ = 0 := hmin.deriv_eq_zero
  linarith
/-- Error-tolerant algebraic ledger at a penalized positive maximum of
`q = W'`.  The exact maximum identities `q' = 0`, `q'' ≤ 0`, and vanishing
transport are replaced by errors of size `eta`. -/
theorem paperWaveOperator_deriv_at_approx_pos_max_le_of_expanded_terms
    {p : CMParams} {c a M BV BV2 BVd Cmono eta : ℝ}
    {u W : ℝ → ℝ} {x₀ : ℝ}
    {q q' q'' goodSlope goodTransport goodForcing goodDiagonal : ℝ}
    {reactionCoeff v2Coeff vCoeff : ℝ}
    (hq : q = deriv W x₀)
    (hpaper :
      deriv (fun x => paperWaveOperator p c u W x) x₀ =
        q'' + c * q' + goodSlope + goodTransport + goodForcing + goodDiagonal
          + (reactionCoeff + v2Coeff + vCoeff) * q)
    (hqpos : 0 < q)
    (hq'_abs : |q'| ≤ eta)
    (hq''_le : q'' ≤ eta)
    (hgoodSlope : goodSlope ≤ 0)
    (hgoodTransport : goodTransport ≤
      a * p.m * M ^ (p.m - 1) * BVd * eta)
    (hgoodForcing : goodForcing ≤ 0)
    (hgoodDiagonal : goodDiagonal ≤ 0)
    (hreaction : reactionCoeff ≤ reactionLip p.α M)
    (hV2 : v2Coeff ≤ a * p.m * M ^ (p.m - 1) * BV2)
    (hV : vCoeff ≤ a * p.m * M ^ (p.m - 1) * BV)
    (hCmono : paperCmono p a M BV BV2 ≤ Cmono) :
    deriv (fun x => paperWaveOperator p c u W x) x₀ ≤
      Cmono * deriv W x₀ +
        (1 + |c| + a * p.m * M ^ (p.m - 1) * BVd) * eta := by
  have hcq : c * q' ≤ |c| * eta := by
    calc
      c * q' ≤ |c * q'| := le_abs_self _
      _ = |c| * |q'| := abs_mul _ _
      _ ≤ |c| * eta :=
        mul_le_mul_of_nonneg_left hq'_abs (abs_nonneg c)
  have hcoeff :
      reactionCoeff + v2Coeff + vCoeff ≤ Cmono := by
    unfold paperCmono at hCmono
    linarith
  have hcoeff_mul :
      (reactionCoeff + v2Coeff + vCoeff) * q ≤ Cmono * q :=
    mul_le_mul_of_nonneg_right hcoeff hqpos.le
  rw [hpaper, ← hq]
  nlinarith
/-- Structural realization of the approximate Route-A ledger. -/
theorem paperWaveOperator_deriv_at_approx_pos_max_le_of_structural
    {p : CMParams} {c a M BV BV2 BVd Cmono eta : ℝ}
    {u W : ℝ → ℝ} {x₀ : ℝ}
    (ha : a = -p.χ) (hχ : p.χ ≤ 0)
    (hW0 : HasDerivAt W (deriv W x₀) x₀)
    (hW1 : HasDerivAt (deriv W) (deriv (deriv W) x₀) x₀)
    (hW2 : HasDerivAt (iteratedDeriv 2 W)
      (deriv (deriv (deriv W)) x₀) x₀)
    (hVreg : ContDiff ℝ 2 (frozenElliptic p u))
    (hWrange : ∀ x, W x ∈ Set.Icc (0 : ℝ) M)
    (hVderiv_nonpos : ∀ x, deriv (frozenElliptic p u) x ≤ 0)
    (hVderiv_bound : ∀ x, |deriv (frozenElliptic p u) x| ≤ BVd)
    (hVbound : ∀ x, |frozenElliptic p u x| ≤ BV)
    (hV2bound : ∀ x, |deriv (deriv (frozenElliptic p u)) x| ≤ BV2)
    (hBVd : 0 ≤ BVd) (heta : 0 < eta)
    (hqpos : 0 < deriv W x₀)
    (hqSlope : |deriv (deriv W) x₀| < eta)
    (hqSecond : deriv (deriv (deriv W)) x₀ < eta)
    (hCmono : paperCmono p a M BV BV2 ≤ Cmono) :
    deriv (fun x => paperWaveOperator p c u W x) x₀ ≤
      Cmono * deriv W x₀ +
        (1 + |c| + a * p.m * M ^ (p.m - 1) * BVd) * eta := by
  have _ := heta
  have ha_nonneg : 0 ≤ a := by
    rw [ha]
    linarith
  have hWpos : 0 < W x₀ :=
    paperWaveOperator_posMax_value_pos (W := W) (M := M) hWrange hqpos
  have hW_nonneg : 0 ≤ W x₀ := hWpos.le
  have hW_le_M : W x₀ ≤ M := (hWrange x₀).2
  have hM_nonneg : 0 ≤ M := le_trans hW_nonneg hW_le_M
  have hV0 : HasDerivAt (frozenElliptic p u)
      (deriv (frozenElliptic p u) x₀) x₀ :=
    (hVreg.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hV1 : HasDerivAt (deriv (frozenElliptic p u))
      (deriv (deriv (frozenElliptic p u)) x₀) x₀ := by
    have h := (hVreg.differentiable_iteratedDeriv 1 (by norm_num)).differentiableAt.hasDerivAt
      (x := x₀)
    simpa [iteratedDeriv_one] using h
  let slopeQuad : ℝ :=
    a * p.m * (p.m - 1) * (W x₀) ^ (p.m - 2) * (deriv W x₀)^2 *
      deriv (frozenElliptic p u) x₀
  let transport : ℝ :=
    a * p.m * (W x₀) ^ (p.m - 1) * deriv (frozenElliptic p u) x₀ *
      deriv (deriv W) x₀
  let vForcing : ℝ :=
    a * (W x₀) ^ p.m * deriv (frozenElliptic p u) x₀
  let diagonal : ℝ :=
    -a * (p.m + p.γ) * (W x₀) ^ (p.m + p.γ - 1) * deriv W x₀
  let reactionCoeff : ℝ :=
    1 - (W x₀) ^ p.α - p.α * (W x₀ * (W x₀) ^ (p.α - 1))
  let v2Coeff : ℝ :=
    a * p.m * (W x₀) ^ (p.m - 1) *
      deriv (deriv (frozenElliptic p u)) x₀
  let vCoeff : ℝ :=
    a * p.m * (W x₀) ^ (p.m - 1) * frozenElliptic p u x₀
  have hpaper :
      deriv (fun x => paperWaveOperator p c u W x) x₀ =
        deriv (deriv (deriv W)) x₀ + c * deriv (deriv W) x₀ +
          slopeQuad + transport + vForcing + diagonal +
          (reactionCoeff + v2Coeff + vCoeff) * deriv W x₀ := by
    have hderiv := (paperWaveOperator_hasDerivAt_of_profile_derivatives
      (p := p) (c := c) (a := a) (u := u) (W := W) (x₀ := x₀)
      ha hW0 hW1 hW2 hV0 hV1 hWpos).deriv
    dsimp [slopeQuad, transport, vForcing, diagonal, reactionCoeff,
      v2Coeff, vCoeff]
    convert hderiv using 1; ring_nf
  have hslope : slopeQuad ≤ 0 := by
    have hm0 : 0 ≤ p.m := by linarith [p.hm]
    have hm1 : 0 ≤ p.m - 1 := by linarith [p.hm]
    have hpow : 0 ≤ (W x₀) ^ (p.m - 2) := Real.rpow_nonneg hW_nonneg _
    have hq2 : 0 ≤ (deriv W x₀)^2 := sq_nonneg _
    have hcoef :
        0 ≤ a * p.m * (p.m - 1) * (W x₀) ^ (p.m - 2) *
          (deriv W x₀)^2 := by positivity
    dsimp [slopeQuad]
    exact mul_nonpos_of_nonneg_of_nonpos hcoef (hVderiv_nonpos x₀)
  have hpow_le :
      (W x₀) ^ (p.m - 1) ≤ M ^ (p.m - 1) :=
    Real.rpow_le_rpow hW_nonneg hW_le_M (sub_nonneg.mpr p.hm)
  have hm0 : 0 ≤ p.m := by linarith [p.hm]
  have hleft_nonneg : 0 ≤ a * p.m := mul_nonneg ha_nonneg hm0
  have hcoef_nonneg : 0 ≤ a * p.m * (W x₀) ^ (p.m - 1) := by positivity
  have hcoefM_nonneg : 0 ≤ a * p.m * M ^ (p.m - 1) := by positivity
  have hcoef_le :
      a * p.m * (W x₀) ^ (p.m - 1) ≤
        a * p.m * M ^ (p.m - 1) :=
    mul_le_mul_of_nonneg_left hpow_le hleft_nonneg
  have htransport : transport ≤
      a * p.m * M ^ (p.m - 1) * BVd * eta := by
    have hPV :
        a * p.m * (W x₀) ^ (p.m - 1) *
            |deriv (frozenElliptic p u) x₀| ≤
          a * p.m * M ^ (p.m - 1) * BVd :=
      mul_le_mul hcoef_le (hVderiv_bound x₀)
        (abs_nonneg _) hcoefM_nonneg
    have hprod :
        |a * p.m * (W x₀) ^ (p.m - 1) *
            deriv (frozenElliptic p u) x₀ * deriv (deriv W) x₀| ≤
          a * p.m * M ^ (p.m - 1) * BVd * eta := by
      rw [abs_mul, abs_mul, abs_of_nonneg hcoef_nonneg]
      exact mul_le_mul hPV hqSlope.le (abs_nonneg _)
        (mul_nonneg hcoefM_nonneg hBVd)
    exact (le_abs_self transport).trans (by simpa [transport] using hprod)
  have hvForcing : vForcing ≤ 0 := by
    have hpow : 0 ≤ (W x₀) ^ p.m := Real.rpow_nonneg hW_nonneg _
    have hcoef : 0 ≤ a * (W x₀) ^ p.m := by positivity
    dsimp [vForcing]
    exact mul_nonpos_of_nonneg_of_nonpos hcoef (hVderiv_nonpos x₀)
  have hdiagonal : diagonal ≤ 0 := by
    have hpow : 0 ≤ (W x₀) ^ (p.m + p.γ - 1) :=
      Real.rpow_nonneg hW_nonneg _
    have hcoef :
        0 ≤ a * (p.m + p.γ) * (W x₀) ^ (p.m + p.γ - 1) *
          deriv W x₀ := by
      have hmg : 0 ≤ p.m + p.γ := by linarith [p.hm, p.hγ]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg ha_nonneg hmg) hpow) hqpos.le
    dsimp [diagonal]
    nlinarith
  have hreaction : reactionCoeff ≤ reactionLip p.α M := by
    have hWα : 0 ≤ (W x₀) ^ p.α := Real.rpow_nonneg hW_nonneg _
    have hWαm1 : 0 ≤ (W x₀) ^ (p.α - 1) := Real.rpow_nonneg hW_nonneg _
    have hα0 : 0 ≤ p.α := le_trans zero_le_one p.hα
    have hprod : 0 ≤ p.α * (W x₀ * (W x₀) ^ (p.α - 1)) :=
      mul_nonneg hα0 (mul_nonneg hW_nonneg hWαm1)
    have hMα : 0 ≤ M ^ p.α := Real.rpow_nonneg hM_nonneg _
    have hαplus : 0 ≤ p.α + 1 := by linarith [p.hα]
    have hMterm : 0 ≤ (p.α + 1) * M ^ p.α :=
      mul_nonneg hαplus hMα
    dsimp [reactionCoeff]
    unfold reactionLip
    nlinarith [hWα, hprod, hMterm]
  have hv2 : v2Coeff ≤ a * p.m * M ^ (p.m - 1) * BV2 := by
    have hDle : deriv (deriv (frozenElliptic p u)) x₀ ≤ BV2 :=
      le_trans (le_abs_self _) (hV2bound x₀)
    have hBV2_nonneg : 0 ≤ BV2 :=
      le_trans (abs_nonneg _) (hV2bound x₀)
    dsimp [v2Coeff]
    calc
      a * p.m * (W x₀) ^ (p.m - 1) *
          deriv (deriv (frozenElliptic p u)) x₀
          ≤ a * p.m * (W x₀) ^ (p.m - 1) * BV2 :=
        mul_le_mul_of_nonneg_left hDle hcoef_nonneg
      _ ≤ a * p.m * M ^ (p.m - 1) * BV2 :=
        mul_le_mul_of_nonneg_right hcoef_le hBV2_nonneg
  have hv : vCoeff ≤ a * p.m * M ^ (p.m - 1) * BV := by
    have hVle : frozenElliptic p u x₀ ≤ BV :=
      le_trans (le_abs_self _) (hVbound x₀)
    have hBV_nonneg : 0 ≤ BV := le_trans (abs_nonneg _) (hVbound x₀)
    dsimp [vCoeff]
    calc
      a * p.m * (W x₀) ^ (p.m - 1) * frozenElliptic p u x₀
          ≤ a * p.m * (W x₀) ^ (p.m - 1) * BV :=
        mul_le_mul_of_nonneg_left hVle hcoef_nonneg
      _ ≤ a * p.m * M ^ (p.m - 1) * BV :=
        mul_le_mul_of_nonneg_right hcoef_le hBV_nonneg
  exact paperWaveOperator_deriv_at_approx_pos_max_le_of_expanded_terms
    (p := p) (c := c) (a := a) (M := M) (BV := BV) (BV2 := BV2)
    (BVd := BVd) (Cmono := Cmono) (eta := eta)
    (u := u) (W := W) (x₀ := x₀)
    (q := deriv W x₀) (q' := deriv (deriv W) x₀)
    (q'' := deriv (deriv (deriv W)) x₀)
    (goodSlope := slopeQuad) (goodTransport := transport)
    (goodForcing := vForcing) (goodDiagonal := diagonal)
    (reactionCoeff := reactionCoeff) (v2Coeff := v2Coeff) (vCoeff := vCoeff)
    rfl hpaper hqpos hqSlope.le hqSecond.le hslope htransport
    hvForcing hdiagonal hreaction hv2 hv hCmono
/-- Tail-free differentiated maximum principle.  Boundedness of `q` replaces
both endpoint limits: a positive value produces penalized almost-maxima, while
the strict gap `Cmono < λ` absorbs their derivative errors. -/
theorem smooth_paperStep_deriv_nonpos_of_quasiMonotone_tailfree
    {p : CMParams} {c lam Cmono E Q : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam)
    (hsmall : (1 / lam) * Cmono < 1)
    (hE : 0 ≤ E)
    (hstep_deriv : ∀ x,
      deriv W x - (1 / lam) *
          deriv (fun y => paperWaveOperator p c u W y) x = deriv Z x)
    (hZderiv : ∀ x, deriv Z x ≤ 0)
    (hq2 : ContDiff ℝ 2 (fun x => deriv W x))
    (hqbound : ∀ x, |deriv W x| ≤ Q)
    (hmono_approx : ∀ eta, 0 < eta → ∀ x₀,
      0 < deriv W x₀ →
      |deriv (deriv W) x₀| < eta →
      deriv (deriv (deriv W)) x₀ < eta →
      deriv (fun x => paperWaveOperator p c u W x) x₀ ≤
        Cmono * deriv W x₀ + E * eta) :
    ∀ x, deriv W x ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₁, hx₁⟩ := hcon
  have hClam : Cmono < lam := by
    have hmul := mul_lt_mul_of_pos_left hsmall hlam
    have hlamne : lam ≠ 0 := ne_of_gt hlam
    field_simp [hlamne] at hmul
    linarith
  let eta : ℝ := (lam - Cmono) * deriv W x₁ / (4 * (E + 1))
  have heta : 0 < eta := by
    dsimp [eta]
    exact div_pos (mul_pos (sub_pos.mpr hClam) hx₁)
      (mul_pos (by norm_num) (by linarith))
  obtain ⟨x₀, hqvalue, hqSlope, hqSecond⟩ :=
    exists_approx_positive_max_deriv_data
      (f := fun x => deriv W x) (A := Q) (eta := eta) (x₁ := x₁)
      hq2 hqbound hx₁ heta
  have hqpos : 0 < deriv W x₀ := by
    linarith
  have hA := hmono_approx eta heta x₀ hqpos hqSlope hqSecond
  have hstep₀ := hstep_deriv x₀
  have hA_lower : lam * deriv W x₀ ≤
      deriv (fun x => paperWaveOperator p c u W x) x₀ := by
    have hdiv : deriv W x₀ ≤
        (1 / lam) * deriv (fun x => paperWaveOperator p c u W x) x₀ := by
      linarith [hZderiv x₀]
    have hmul := mul_le_mul_of_nonneg_left hdiv hlam.le
    have hlamne : lam ≠ 0 := ne_of_gt hlam
    calc
      lam * deriv W x₀ ≤ lam * ((1 / lam) *
          deriv (fun x => paperWaveOperator p c u W x) x₀) := hmul
      _ = deriv (fun x => paperWaveOperator p c u W x) x₀ := by
        field_simp [hlamne]
  have hEeta : E * eta < (lam - Cmono) * deriv W x₁ / 4 := by
    dsimp [eta]
    have hE1 : E < E + 1 := by linarith
    have hbase : 0 < (lam - Cmono) * deriv W x₁ :=
      mul_pos (sub_pos.mpr hClam) hx₁
    have hden : 0 < 4 * (E + 1) :=
      mul_pos (by norm_num) (by linarith)
    have hscaled : E * ((lam - Cmono) * deriv W x₁) <
        (E + 1) * ((lam - Cmono) * deriv W x₁) :=
      mul_lt_mul_of_pos_right hE1 hbase
    calc
      E * ((lam - Cmono) * deriv W x₁ / (4 * (E + 1))) =
          (E * ((lam - Cmono) * deriv W x₁)) / (4 * (E + 1)) := by ring
      _ < ((E + 1) * ((lam - Cmono) * deriv W x₁)) /
          (4 * (E + 1)) := (div_lt_div_iff_of_pos_right hden).2 hscaled
      _ = (lam - Cmono) * deriv W x₁ / 4 := by
        field_simp [ne_of_gt (show 0 < E + 1 by linarith)]
  have hqscaled :
      (lam - Cmono) * (deriv W x₁ / 2) <
        (lam - Cmono) * deriv W x₀ :=
    mul_lt_mul_of_pos_left hqvalue (sub_pos.mpr hClam)
  have hgap_le :
      (lam - Cmono) * deriv W x₀ ≤ E * eta := by
    linarith [hA_lower, hA]
  have hbase : 0 < (lam - Cmono) * deriv W x₁ :=
    mul_pos (sub_pos.mpr hClam) hx₁
  have hquarter :
      (lam - Cmono) * deriv W x₁ / 4 <
        (lam - Cmono) * (deriv W x₁ / 2) := by
    calc
      (lam - Cmono) * deriv W x₁ / 4 <
          (lam - Cmono) * deriv W x₁ / 2 := by linarith
      _ = (lam - Cmono) * (deriv W x₁ / 2) := by ring
  exact (not_lt_of_ge hgap_le)
    (lt_trans (lt_trans hEeta hquarter) hqscaled)
/-- Structural Route-A input with the differentiated step equation removed.

The producer obtains `step_deriv` by differentiating the implicit step equation
with `paperStep_stepDeriv_of_implicit`.  This structure deliberately does not
carry `C³ W` or derivative tails for the raw step; those data belong only to
smooth approximants. -/
structure PaperStepWaveDerivativeStructuralData
    (p : CMParams) (c lam Cmono : ℝ) (u Z W : ℝ → ℝ) where
  hsmall : (1 / lam) * Cmono < 1
  a : ℝ
  M : ℝ
  BV : ℝ
  BV2 : ℝ
  ha : a = -p.χ
  hχ : p.χ ≤ 0
  V_reg : ContDiff ℝ 2 (frozenElliptic p u)
  V_deriv_nonpos : ∀ x, deriv (frozenElliptic p u) x ≤ 0
  V_deriv_bound : ∀ x, |deriv (frozenElliptic p u) x| ≤ BV
  V_bound : ∀ x, |frozenElliptic p u x| ≤ BV
  V2_bound : ∀ x, |deriv (deriv (frozenElliptic p u)) x| ≤ BV2
  Cmono_bound : paperCmono p a M BV BV2 ≤ Cmono
/-- Tail-free structural Route-A theorem.  It consumes only the global Green
derivative bound, not derivative limits at either endpoint. -/
theorem paperStep_antitone_of_structuralData_tailfree
    {p : CMParams} {c lam Cmono Q : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam)
    (hd : PaperStepWaveDerivativeStructuralData p c lam Cmono u Z W)
    (hWreg : ContDiff ℝ 3 W)
    (hwave : Differentiable ℝ (fun y => paperWaveOperator p c u W y))
    (hWrange : ∀ x, W x ∈ Set.Icc (0 : ℝ) hd.M)
    (hstep : ∀ x, paperImplicitStepOp p c (1 / lam) u W x = Z x)
    (hZderiv : ∀ x, deriv Z x ≤ 0)
    (hqbound : ∀ x, |deriv W x| ≤ Q) :
    Antitone W := by
  let E : ℝ := 1 + |c| + hd.a * p.m * hd.M ^ (p.m - 1) * hd.BV
  have ha0 : 0 ≤ hd.a := by
    rw [hd.ha]
    linarith [hd.hχ]
  have hM0 : 0 ≤ hd.M := le_trans (hWrange 0).1 (hWrange 0).2
  have hBV0 : 0 ≤ hd.BV :=
    le_trans (abs_nonneg (frozenElliptic p u 0)) (hd.V_bound 0)
  have hE : 0 ≤ E := by
    dsimp [E]
    have hm0 : 0 ≤ p.m := by linarith [p.hm]
    have hpow0 : 0 ≤ hd.M ^ (p.m - 1) := Real.rpow_nonneg hM0 _
    have hterm : 0 ≤ hd.a * p.m * hd.M ^ (p.m - 1) * hd.BV :=
      mul_nonneg (mul_nonneg (mul_nonneg ha0 hm0) hpow0) hBV0
    exact add_nonneg (add_nonneg zero_le_one (abs_nonneg c)) hterm
  have hq2 : ContDiff ℝ 2 (fun x => deriv W x) := by
    have hW3 : ContDiff ℝ ((2 : ℕ∞) + 1) W := by
      norm_num at hWreg ⊢
      exact hWreg
    exact (contDiff_succ_iff_deriv.mp hW3).2.2
  have hstep_deriv : ∀ x,
      deriv W x - (1 / lam) *
          deriv (fun y => paperWaveOperator p c u W y) x = deriv Z x :=
    paperStep_stepDeriv_of_implicit
      (p := p) (c := c) (lam := lam) (u := u) (Z := Z) (W := W)
      hstep (hWreg.differentiable (by norm_num)) hwave
  have hmono : ∀ eta, 0 < eta → ∀ x₀,
      0 < deriv W x₀ →
      |deriv (deriv W) x₀| < eta →
      deriv (deriv (deriv W)) x₀ < eta →
      deriv (fun x => paperWaveOperator p c u W x) x₀ ≤
        Cmono * deriv W x₀ + E * eta := by
    intro eta heta x₀ hqpos hqSlope hqSecond
    have hW0 : HasDerivAt W (deriv W x₀) x₀ :=
      (hWreg.differentiable (by norm_num) x₀).hasDerivAt
    have hW1 : HasDerivAt (deriv W) (deriv (deriv W) x₀) x₀ := by
      have h := (hWreg.differentiable_iteratedDeriv 1
        (by norm_num) x₀).hasDerivAt
      simpa [iteratedDeriv_one] using h
    have hW2 : HasDerivAt (iteratedDeriv 2 W)
        (deriv (deriv (deriv W)) x₀) x₀ := by
      have h := (hWreg.differentiable_iteratedDeriv 2
        (by norm_num) x₀).hasDerivAt
      simpa [iteratedDeriv_succ, iteratedDeriv_zero, iteratedDeriv_one] using h
    exact paperWaveOperator_deriv_at_approx_pos_max_le_of_structural
      (p := p) (c := c) (a := hd.a) (M := hd.M) (BV := hd.BV)
      (BV2 := hd.BV2) (BVd := hd.BV) (Cmono := Cmono) (eta := eta)
      (u := u) (W := W) (x₀ := x₀)
      hd.ha hd.hχ hW0 hW1 hW2 hd.V_reg hWrange hd.V_deriv_nonpos
      hd.V_deriv_bound hd.V_bound hd.V2_bound hBV0 heta hqpos
      hqSlope hqSecond hd.Cmono_bound
  have hqnonpos := smooth_paperStep_deriv_nonpos_of_quasiMonotone_tailfree
    (p := p) (c := c) (lam := lam) (Cmono := Cmono) (E := E) (Q := Q)
    (u := u) (Z := Z) (W := W)
    hlam hd.hsmall hE hstep_deriv hZderiv hq2 hqbound hmono
  exact antitone_of_deriv_nonpos
    (hWreg.differentiable (by norm_num)) hqnonpos
end Chemotaxis.Paper1
end
end



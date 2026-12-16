-- Prove2me | solution 1 for Chemotaxis.Paper1.volterra_const_invSqrt_profile_bound_of_bddAbove
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:11:39.905796+00:00
-- url     : https://prove2.me/submissions/d8538b08-91ef-4b11-a6ba-43b271e4f040

import Definitions.hex_76.hex_e0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityVolterra
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Convolution with the gradient kernel preserves the inverse-square-root
profile, with the exact beta-half constant. -/
theorem intervalIntegral_invSqrt_mul_le_of_invSqrt_majorant
    {r A : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : IntervalIntegrable
      (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ)) * f s) volume 0 r)
    (hmajor : ∀ s ∈ Set.Icc (0 : ℝ) r,
      f s ≤ A * s ^ (-(1 / 2 : ℝ))) :
    (∫ s in (0 : ℝ)..r, (r - s) ^ (-(1 / 2 : ℝ)) * f s) ≤
      A * Real.pi := by
  let beta : ℝ → ℝ := fun s =>
    (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))
  have hbeta : IntervalIntegrable beta volume 0 r := by
    simpa only [beta] using intervalIntegrable_betaHalf_kernel hr
  have hupper : IntervalIntegrable (fun s => A * beta s) volume 0 r :=
    hbeta.const_mul A
  calc
    (∫ s in (0 : ℝ)..r, (r - s) ^ (-(1 / 2 : ℝ)) * f s) ≤
        ∫ s in (0 : ℝ)..r, A * beta s := by
      apply intervalIntegral.integral_mono_on hr.le hf hupper
      intro s hs
      calc
        (r - s) ^ (-(1 / 2 : ℝ)) * f s ≤
            (r - s) ^ (-(1 / 2 : ℝ)) *
              (A * s ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hmajor s hs)
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
        _ = A * beta s := by simp only [beta]; ring
    _ = A * (∫ s in (0 : ℝ)..r, beta s) := by
      rw [intervalIntegral.integral_const_mul]
    _ = A * Real.pi := by
      rw [show (∫ s in (0 : ℝ)..r, beta s) = Real.pi by
        simpa only [beta] using intervalIntegral_betaHalf_kernel_eq_pi hr]
end Chemotaxis.Paper1
end
end

section
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Exact mass of the inverse-square-root profile based at the left endpoint. -/
theorem intervalIntegral_invSqrt_eq_two_sqrt
    {t : ℝ} (_ht : 0 < t) :
    (∫ s in (0 : ℝ)..t, s ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt t := by
  have hrpow := integral_rpow
    (a := (0 : ℝ)) (b := t) (r := -(1 / 2 : ℝ))
    (Or.inl (by norm_num))
  rw [hrpow]
  have hzero : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 :=
    Real.zero_rpow (by norm_num)
  rw [show (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) by ring,
    hzero, sub_zero, show t ^ (1 / 2 : ℝ) = Real.sqrt t by
      exact (Real.sqrt_eq_rpow t).symm]
  ring
/-- One scaled Henry step.  If a history is bounded by the tentative profile
`S / √t` on `(0,t]`, then its Volterra inequality improves the scaled value
at `t` by the explicit constant and inverse-square-root kernel masses. -/
theorem henry_invSqrt_scaled_step_of_majorant
    {T A C0 C1 S t : ℝ} {r : ℝ → ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) T)
    (_hA : 0 ≤ A) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hS : 0 ≤ S)
    (hr0 : r 0 ≤ 0)
    (hr_int : IntervalIntegrable r volume 0 t)
    (hconv_int : IntervalIntegrable
      (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ)) * r s) volume 0 t)
    (hmajor : ∀ s ∈ Set.Ioc (0 : ℝ) t,
      r s ≤ S * s ^ (-(1 / 2 : ℝ)))
    (hself : r t ≤
      A * t ^ (-(1 / 2 : ℝ)) +
        C0 * (∫ s in (0 : ℝ)..t, r s) +
        C1 * (∫ s in (0 : ℝ)..t,
          (t - s) ^ (-(1 / 2 : ℝ)) * r s)) :
    Real.sqrt t * r t ≤
      A + (2 * C0 * T + C1 * Real.pi * Real.sqrt T) * S := by
  have htpos : 0 < t := ht.1
  have htT : t ≤ T := ht.2
  have hmajor_closed : ∀ s ∈ Set.Icc (0 : ℝ) t,
      r s ≤ S * s ^ (-(1 / 2 : ℝ)) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst s
      simpa using hr0
    · exact hmajor s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩
  have hinv : IntervalIntegrable
      (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hr_le :
      (∫ s in (0 : ℝ)..t, r s) ≤ 2 * S * Real.sqrt t := by
    calc
      (∫ s in (0 : ℝ)..t, r s) ≤
          ∫ s in (0 : ℝ)..t, S * s ^ (-(1 / 2 : ℝ)) := by
        exact intervalIntegral.integral_mono_on htpos.le hr_int
          (hinv.const_mul S) hmajor_closed
      _ = S * (2 * Real.sqrt t) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral_invSqrt_eq_two_sqrt htpos]
      _ = 2 * S * Real.sqrt t := by ring
  have hconv_le :
      (∫ s in (0 : ℝ)..t,
          (t - s) ^ (-(1 / 2 : ℝ)) * r s) ≤ S * Real.pi :=
    intervalIntegral_invSqrt_mul_le_of_invSqrt_majorant
      htpos hconv_int hmajor_closed
  have hinside :
      A * t ^ (-(1 / 2 : ℝ)) +
          C0 * (∫ s in (0 : ℝ)..t, r s) +
          C1 * (∫ s in (0 : ℝ)..t,
            (t - s) ^ (-(1 / 2 : ℝ)) * r s) ≤
        A * t ^ (-(1 / 2 : ℝ)) +
          C0 * (2 * S * Real.sqrt t) + C1 * (S * Real.pi) := by
    have h0 := mul_le_mul_of_nonneg_left hr_le hC0
    have h1 := mul_le_mul_of_nonneg_left hconv_le hC1
    linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hscaled :
      Real.sqrt t * r t ≤
        Real.sqrt t *
          (A * t ^ (-(1 / 2 : ℝ)) +
            C0 * (2 * S * Real.sqrt t) + C1 * (S * Real.pi)) := by
    exact (mul_le_mul_of_nonneg_left hself hsqrt_nonneg).trans
      (mul_le_mul_of_nonneg_left hinside hsqrt_nonneg)
  have hrpow : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg htpos.le, Real.sqrt_eq_rpow]
  have hsqrt_ne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr htpos)
  have hsqrt_rpow : Real.sqrt t * t ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [hrpow]
    exact mul_inv_cancel₀ hsqrt_ne
  have hsqrt_sq : Real.sqrt t * Real.sqrt t = t := by
    nlinarith [Real.sq_sqrt htpos.le]
  have hexact :
      Real.sqrt t *
          (A * t ^ (-(1 / 2 : ℝ)) +
            C0 * (2 * S * Real.sqrt t) + C1 * (S * Real.pi)) =
        A + (2 * C0 * t + C1 * Real.pi * Real.sqrt t) * S := by
    calc
      _ = A * (Real.sqrt t * t ^ (-(1 / 2 : ℝ))) +
          2 * C0 * S * (Real.sqrt t * Real.sqrt t) +
          C1 * Real.pi * Real.sqrt t * S := by ring
      _ = A + (2 * C0 * t + C1 * Real.pi * Real.sqrt t) * S := by
        rw [hsqrt_rpow, hsqrt_sq]
        ring
  have hsqrt_le : Real.sqrt t ≤ Real.sqrt T := Real.sqrt_le_sqrt htT
  have hconst :
      2 * C0 * t + C1 * Real.pi * Real.sqrt t ≤
        2 * C0 * T + C1 * Real.pi * Real.sqrt T := by
    have hlin : 2 * C0 * t ≤ 2 * C0 * T :=
      mul_le_mul_of_nonneg_left htT (by positivity)
    have hsqrt_part : C1 * Real.pi * Real.sqrt t ≤
        C1 * Real.pi * Real.sqrt T :=
      mul_le_mul_of_nonneg_left hsqrt_le
        (mul_nonneg hC1 Real.pi_pos.le)
    linarith
  calc
    Real.sqrt t * r t ≤
        A + (2 * C0 * t + C1 * Real.pi * Real.sqrt t) * S := by
      rw [← hexact]
      exact hscaled
    _ ≤ A + (2 * C0 * T + C1 * Real.pi * Real.sqrt T) * S := by
      simpa [add_comm] using
        (add_le_add_left (mul_le_mul_of_nonneg_right hconst hS) A)
/-- Singular Gronwall--Henry closure for a single nonnegative history.  The
boundedness hypothesis is only for the scaled scalar profile; in the PDE
application it follows from the continuous finite-difference history on a
compact positive-time window. -/
theorem henry_invSqrt_bound_of_self_volterra
    {T A C0 C1 : ℝ} {r : ℝ → ℝ}
    (hT : 0 < T) (hA : 0 ≤ A) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hq_lt : 2 * C0 * T + C1 * Real.pi * Real.sqrt T < 1)
    (hr0 : r 0 ≤ 0)
    (hr_nonneg : ∀ t ∈ Set.Ioc (0 : ℝ) T, 0 ≤ r t)
    (hr_int : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      IntervalIntegrable r volume 0 t)
    (hconv_int : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      IntervalIntegrable
        (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ)) * r s) volume 0 t)
    (hself : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      r t ≤ A * t ^ (-(1 / 2 : ℝ)) +
        C0 * (∫ s in (0 : ℝ)..t, r s) +
        C1 * (∫ s in (0 : ℝ)..t,
          (t - s) ^ (-(1 / 2 : ℝ)) * r s))
    (hBdd : BddAbove
      ((fun t : ℝ => Real.sqrt t * r t) '' Set.Ioc (0 : ℝ) T)) :
    ∀ t ∈ Set.Ioc (0 : ℝ) T,
      r t ≤
        (A / (1 - (2 * C0 * T + C1 * Real.pi * Real.sqrt T))) *
          t ^ (-(1 / 2 : ℝ)) := by
  let E : Set ℝ :=
    (fun t : ℝ => Real.sqrt t * r t) '' Set.Ioc (0 : ℝ) T
  let S : ℝ := sSup E
  have ht0 : T / 2 ∈ Set.Ioc (0 : ℝ) T := by
    constructor <;> linarith
  have hE_nonempty : E.Nonempty := by
    exact ⟨Real.sqrt (T / 2) * r (T / 2), ⟨T / 2, ht0, rfl⟩⟩
  have hBddE : BddAbove E := by simpa only [E] using hBdd
  have hS_nonneg : 0 ≤ S := by
    have hmember : Real.sqrt (T / 2) * r (T / 2) ∈ E :=
      ⟨T / 2, ht0, rfl⟩
    have hleS : Real.sqrt (T / 2) * r (T / 2) ≤ S := by
      exact le_csSup hBddE hmember
    have hleft : 0 ≤ Real.sqrt (T / 2) * r (T / 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (hr_nonneg (T / 2) ht0)
    exact hleft.trans hleS
  have hprofile : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      r t ≤ S * t ^ (-(1 / 2 : ℝ)) := by
    intro t ht
    have hmem : Real.sqrt t * r t ∈ E := ⟨t, ht, rfl⟩
    have hscaled_le : Real.sqrt t * r t ≤ S := le_csSup hBddE hmem
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
    have hdiv : r t ≤ S / Real.sqrt t := by
      apply (le_div_iff₀ hsqrt_pos).2
      simpa [mul_comm] using hscaled_le
    have hrpow : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
      rw [Real.rpow_neg ht.1.le, Real.sqrt_eq_rpow]
    calc
      r t ≤ S / Real.sqrt t := hdiv
      _ = S * t ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, hrpow]
  have hscaled_step : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      Real.sqrt t * r t ≤
        A + (2 * C0 * T + C1 * Real.pi * Real.sqrt T) * S := by
    intro t ht
    apply henry_invSqrt_scaled_step_of_majorant ht hA hC0 hC1 hS_nonneg
      hr0 (hr_int t ht) (hconv_int t ht)
    · intro s hs
      exact hprofile s ⟨hs.1, hs.2.trans ht.2⟩
    · exact hself t ht
  have hS_step :
      S ≤ A + (2 * C0 * T + C1 * Real.pi * Real.sqrt T) * S := by
    apply csSup_le hE_nonempty
    intro z hz
    rcases hz with ⟨t, ht, rfl⟩
    exact hscaled_step t ht
  have hden_pos : 0 < 1 - (2 * C0 * T + C1 * Real.pi * Real.sqrt T) :=
    sub_pos.mpr hq_lt
  have hS_bound :
      S ≤ A / (1 - (2 * C0 * T + C1 * Real.pi * Real.sqrt T)) := by
    apply (le_div_iff₀ hden_pos).2
    nlinarith [hS_step]
  intro t ht
  have hscaled_le : Real.sqrt t * r t ≤ S :=
    le_csSup hBddE ⟨t, ht, rfl⟩
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
  have hdiv : r t ≤
      (A / (1 - (2 * C0 * T + C1 * Real.pi * Real.sqrt T))) /
        Real.sqrt t := by
    apply (le_div_iff₀ hsqrt_pos).2
    simpa [mul_comm] using hscaled_le.trans hS_bound
  have hrpow : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht.1.le, Real.sqrt_eq_rpow]
  calc
    r t ≤
        (A / (1 - (2 * C0 * T + C1 * Real.pi * Real.sqrt T))) /
          Real.sqrt t := hdiv
    _ =
        (A / (1 - (2 * C0 * T + C1 * Real.pi * Real.sqrt T))) *
          t ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, hrpow]
end Chemotaxis.Paper1
end
end

section
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
 theorem rpow_three_halves_eq_sqrt_mul_bdd
    {t : ℝ} (ht : 0 < t) :
    t ^ (3 / 2 : ℝ) = Real.sqrt t * t := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.rpow_add ht, Real.sqrt_eq_rpow]
  simp
end Chemotaxis.Paper1
end
end

open MeasureTheory Set
open scoped Interval
open Chemotaxis
open Chemotaxis.Paper1

theorem solution
    {H A0 A1 F C0 C1 : ℝ} {x : ℝ → ℝ}
    (hH : 0 < H)
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hF : 0 ≤ F)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hx_nonneg : ∀ r ∈ Set.Ioc (0 : ℝ) H, 0 ≤ x r)
    (hx_int : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      IntervalIntegrable x volume 0 r)
    (hconv_int : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      IntervalIntegrable
        (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ)) * x s) volume 0 r)
    (hineq : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      x r ≤ A0 * r ^ (-(1 / 2 : ℝ)) + A1 +
        F * (C0 * r + 2 * C1 * Real.sqrt r) +
        ∫ s in (0 : ℝ)..r,
          (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * x s)
    (hsmall : 2 * C0 * H + Real.pi * C1 * Real.sqrt H < 1)
    (hBdd : BddAbove
      ((fun r : ℝ => Real.sqrt r * x r) '' Set.Ioc (0 : ℝ) H)) :
    ∀ r ∈ Set.Ioc (0 : ℝ) H,
      Real.sqrt r * x r ≤
        (A0 + A1 * Real.sqrt H +
          F * (C0 * H ^ (3 / 2 : ℝ) + 2 * C1 * H)) /
        (1 - (2 * C0 * H + Real.pi * C1 * Real.sqrt H)) := by
  let y : ℝ → ℝ := fun r => if r = 0 then 0 else x r
  let A : ℝ := A0 + A1 * Real.sqrt H +
    F * (C0 * H ^ (3 / 2 : ℝ) + 2 * C1 * H)
  have hA : 0 ≤ A := by
    have hHpow : 0 ≤ H ^ (3 / 2 : ℝ) := Real.rpow_nonneg hH.le _
    dsimp only [A]
    positivity
  have hq : 2 * C0 * H + C1 * Real.pi * Real.sqrt H < 1 := by
    nlinarith [hsmall]
  have hy_nonneg : ∀ r ∈ Set.Ioc (0 : ℝ) H, 0 ≤ y r := by
    intro r hr
    simp only [y, if_neg (ne_of_gt hr.1)]
    exact hx_nonneg r hr
  have hy_int : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      IntervalIntegrable y volume 0 r := by
    intro r hr
    refine IntervalIntegrable.congr ?_ (hx_int r hr)
    intro s hs
    rw [Set.uIoc_of_le hr.1.le] at hs
    simp [y, ne_of_gt hs.1]
  have hyconv_int : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      IntervalIntegrable
        (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ)) * y s) volume 0 r := by
    intro r hr
    refine IntervalIntegrable.congr ?_ (hconv_int r hr)
    intro s hs
    rw [Set.uIoc_of_le hr.1.le] at hs
    simp [y, ne_of_gt hs.1]
  have hint_eq : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      (∫ s in (0 : ℝ)..r,
          (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * y s) =
        ∫ s in (0 : ℝ)..r,
          (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * x s := by
    intro r _hr
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
      simp [MeasureTheory.ae_iff, MeasureTheory.measure_singleton]
    filter_upwards [hne] with s hs _hmem
    simp [y, hs]
  have hyineq : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      y r ≤ A0 * r ^ (-(1 / 2 : ℝ)) + A1 +
        F * (C0 * r + 2 * C1 * Real.sqrt r) +
        ∫ s in (0 : ℝ)..r,
          (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * y s := by
    intro r hr
    rw [show y r = x r by simp [y, ne_of_gt hr.1], hint_eq r hr]
    exact hineq r hr
  have hyself : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      y r ≤ A * r ^ (-(1 / 2 : ℝ)) +
        C0 * (∫ s in (0 : ℝ)..r, y s) +
        C1 * (∫ s in (0 : ℝ)..r,
          (r - s) ^ (-(1 / 2 : ℝ)) * y s) := by
    intro r hr
    have hrpos : 0 < r := hr.1
    have hrH : r ≤ H := hr.2
    have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
    have hsqrt_le : Real.sqrt r ≤ Real.sqrt H := Real.sqrt_le_sqrt hrH
    have hsqrt_rpow : Real.sqrt r * r ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.rpow_neg hrpos.le, ← Real.sqrt_eq_rpow]
      exact mul_inv_cancel₀ (ne_of_gt hsqrt_pos)
    have hsqrt_sq : Real.sqrt r * Real.sqrt r = r :=
      Real.mul_self_sqrt hrpos.le
    have hforce_scaled :
        Real.sqrt r *
            (A0 * r ^ (-(1 / 2 : ℝ)) + A1 +
              F * (C0 * r + 2 * C1 * Real.sqrt r)) ≤ A := by
      have hraw :
          A0 + A1 * Real.sqrt r +
              F * (C0 * (Real.sqrt r * r) + 2 * C1 * r) ≤
            A0 + A1 * Real.sqrt H +
              F * (C0 * (Real.sqrt H * H) + 2 * C1 * H) := by
        gcongr
      calc
        Real.sqrt r *
            (A0 * r ^ (-(1 / 2 : ℝ)) + A1 +
              F * (C0 * r + 2 * C1 * Real.sqrt r)) =
            A0 + A1 * Real.sqrt r +
              F * (C0 * (Real.sqrt r * r) + 2 * C1 * r) := by
                calc
                  _ = A0 * (Real.sqrt r * r ^ (-(1 / 2 : ℝ))) +
                      A1 * Real.sqrt r +
                      F * (C0 * (Real.sqrt r * r) +
                        2 * C1 * (Real.sqrt r * Real.sqrt r)) := by ring
                  _ = _ := by rw [hsqrt_rpow, hsqrt_sq]; ring
        _ ≤ A0 + A1 * Real.sqrt H +
              F * (C0 * (Real.sqrt H * H) + 2 * C1 * H) := hraw
        _ = A := by
          dsimp only [A]
          rw [← rpow_three_halves_eq_sqrt_mul_bdd hH]
    have hforce :
        A0 * r ^ (-(1 / 2 : ℝ)) + A1 +
            F * (C0 * r + 2 * C1 * Real.sqrt r) ≤
          A * r ^ (-(1 / 2 : ℝ)) := by
      apply le_of_mul_le_mul_left (a := Real.sqrt r) ?_ hsqrt_pos
      calc
        Real.sqrt r *
            (A0 * r ^ (-(1 / 2 : ℝ)) + A1 +
              F * (C0 * r + 2 * C1 * Real.sqrt r)) ≤ A := hforce_scaled
        _ = Real.sqrt r * (A * r ^ (-(1 / 2 : ℝ))) := by
          calc
            A = A * (Real.sqrt r * r ^ (-(1 / 2 : ℝ))) := by
              rw [hsqrt_rpow, mul_one]
            _ = _ := by ring
    have hsplit :
        (∫ s in (0 : ℝ)..r,
          (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * y s) =
          C0 * (∫ s in (0 : ℝ)..r, y s) +
          C1 * (∫ s in (0 : ℝ)..r,
            (r - s) ^ (-(1 / 2 : ℝ)) * y s) := by
      have h0 := (hy_int r hr).const_mul C0
      have h1 := (hyconv_int r hr).const_mul C1
      rw [show (fun s : ℝ =>
            (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * y s) =
          fun s : ℝ => C0 * y s +
            C1 * ((r - s) ^ (-(1 / 2 : ℝ)) * y s) by
              funext s; ring,
        intervalIntegral.integral_add h0 h1,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    calc
      y r ≤ A0 * r ^ (-(1 / 2 : ℝ)) + A1 +
          F * (C0 * r + 2 * C1 * Real.sqrt r) +
          ∫ s in (0 : ℝ)..r,
            (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * y s := hyineq r hr
      _ ≤ A * r ^ (-(1 / 2 : ℝ)) +
          C0 * (∫ s in (0 : ℝ)..r, y s) +
          C1 * (∫ s in (0 : ℝ)..r,
            (r - s) ^ (-(1 / 2 : ℝ)) * y s) := by
        rw [hsplit]
        linarith
  have hyBdd : BddAbove
      ((fun r : ℝ => Real.sqrt r * y r) '' Set.Ioc (0 : ℝ) H) := by
    have himage :
        ((fun r : ℝ => Real.sqrt r * y r) '' Set.Ioc (0 : ℝ) H) =
          ((fun r : ℝ => Real.sqrt r * x r) '' Set.Ioc (0 : ℝ) H) := by
      apply Set.image_congr
      intro r hr
      simp [y, ne_of_gt hr.1]
    rw [himage]
    exact hBdd
  have hybound := henry_invSqrt_bound_of_self_volterra
    (T := H) (A := A) (C0 := C0) (C1 := C1) (r := y)
    hH hA hC0 hC1 hq (by simp [y]) hy_nonneg hy_int hyconv_int hyself hyBdd
  intro r hr
  have hrpos : 0 < r := hr.1
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
  have hsqrt_rpow : Real.sqrt r * r ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.rpow_neg hrpos.le, ← Real.sqrt_eq_rpow]
    exact mul_inv_cancel₀ (ne_of_gt hsqrt_pos)
  have hscaled := mul_le_mul_of_nonneg_left (hybound r hr) hsqrt_pos.le
  calc
    Real.sqrt r * x r = Real.sqrt r * y r := by
      simp [y, ne_of_gt hr.1]
    _ ≤ Real.sqrt r *
          (A / (1 - (2 * C0 * H + C1 * Real.pi * Real.sqrt H)) *
            r ^ (-(1 / 2 : ℝ))) := hscaled
    _ = A / (1 - (2 * C0 * H + C1 * Real.pi * Real.sqrt H)) := by
      rw [show Real.sqrt r *
          (A / (1 - (2 * C0 * H + C1 * Real.pi * Real.sqrt H)) *
            r ^ (-(1 / 2 : ℝ))) =
          (A / (1 - (2 * C0 * H + C1 * Real.pi * Real.sqrt H))) *
            (Real.sqrt r * r ^ (-(1 / 2 : ℝ))) by ring,
        hsqrt_rpow, mul_one]
    _ = (A0 + A1 * Real.sqrt H +
          F * (C0 * H ^ (3 / 2 : ℝ) + 2 * C1 * H)) /
        (1 - (2 * C0 * H + Real.pi * C1 * Real.sqrt H)) := by
      dsimp only [A]
      congr 2
      ring

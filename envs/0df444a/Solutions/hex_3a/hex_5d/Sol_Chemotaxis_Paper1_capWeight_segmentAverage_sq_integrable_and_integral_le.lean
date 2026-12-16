-- Prove2me | solution 1 for Chemotaxis.Paper1.capWeight_segmentAverage_sq_integrable_and_integral_le
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:51:13.104764+00:00
-- url     : https://prove2.me/submissions/9ab60673-fc51-4d50-8d81-7a7a27ce92e6

import Definitions.hex_77.hex_dc.Def_Chemotaxis_Paper1_Theorem12TentWeightFiniteness
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeight_continuous (eta R : ℝ) :
    Continuous (capWeight eta R) := by
  unfold capWeight
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  · intro z
    positivity
theorem capWeight_deriv_eq (eta R z : ℝ) :
    deriv (capWeight eta R) z =
      2 * eta * capWeight eta R z /
        (1 + Real.exp (2 * eta * (z - R))) :=
  (capWeight_hasDerivAt eta R z).deriv
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The cap is increasing in its spatial argument when `eta` is nonnegative. -/
theorem capWeight_monotone_space {eta : ℝ} (heta : 0 ≤ eta) (R : ℝ) :
    Monotone (capWeight eta R) := by
  apply monotone_of_deriv_nonneg
  · intro z
    exact (capWeight_hasDerivAt eta R z).differentiableAt
  · intro z
    rw [capWeight_deriv_eq]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) heta)
        (capWeight_pos eta R z).le)
      (by positivity)
/-- Uniform logarithmic-Lipschitz estimate for the logistic cap. -/
theorem capWeight_le_exp_abs_mul
    {eta : ℝ} (heta : 0 ≤ eta) (R x y : ℝ) :
    capWeight eta R x ≤
      Real.exp (2 * eta * |x - y|) * capWeight eta R y := by
  rcases le_total x y with hxy | hyx
  · have hmono : capWeight eta R x ≤ capWeight eta R y :=
      capWeight_monotone_space heta R hxy
    have hexp : 1 ≤ Real.exp (2 * eta * |x - y|) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) heta) (abs_nonneg _))
    calc
      capWeight eta R x ≤ capWeight eta R y := hmono
      _ ≤ Real.exp (2 * eta * |x - y|) * capWeight eta R y := by
        nlinarith [capWeight_pos eta R y]
  · have hden :
        1 + Real.exp (2 * eta * (y - R)) ≤
          1 + Real.exp (2 * eta * (x - R)) := by
      gcongr
    have hdiv :
        Real.exp (2 * eta * x) /
            (1 + Real.exp (2 * eta * (x - R))) ≤
          Real.exp (2 * eta * x) /
            (1 + Real.exp (2 * eta * (y - R))) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _)
        (by positivity) hden
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    unfold capWeight
    calc
      Real.exp (2 * eta * x) /
          (1 + Real.exp (2 * eta * (x - R))) ≤
        Real.exp (2 * eta * x) /
          (1 + Real.exp (2 * eta * (y - R))) := hdiv
      _ = Real.exp (2 * eta * (x - y)) *
          (Real.exp (2 * eta * y) /
            (1 + Real.exp (2 * eta * (y - R)))) := by
        rw [show Real.exp (2 * eta * x) =
            Real.exp (2 * eta * (x - y)) * Real.exp (2 * eta * y) by
          rw [← Real.exp_add]
          congr 1
          ring]
        ring
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Shifting an exact cap-weighted `L²` profile costs only the uniform
exponential ratio factor.  This estimate is independent of the cap radius. -/
theorem capWeight_shift_sq_integrable_and_integral_le
    {eta R d : ℝ} (heta : 0 ≤ eta) {f : ℝ → ℝ}
    (hf : Continuous f)
    (hint : Integrable (fun x : ℝ =>
      capWeight eta R x * |f x| ^ 2)) :
    Integrable (fun x : ℝ =>
        capWeight eta R x * |f (x + d)| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |f (x + d)| ^ 2) ≤
        Real.exp (2 * eta * |d|) *
          ∫ x : ℝ, capWeight eta R x * |f x| ^ 2 := by
  let base : ℝ → ℝ := fun x => capWeight eta R x * |f x| ^ 2
  let shiftedWeight : ℝ → ℝ := fun y =>
    capWeight eta R (y - d) * |f y| ^ 2
  let major : ℝ → ℝ := fun y =>
    Real.exp (2 * eta * |d|) * base y
  have hpoint : ∀ y, shiftedWeight y ≤ major y := by
    intro y
    have hcap := capWeight_le_exp_abs_mul heta R (y - d) y
    have habs : |(y - d) - y| = |d| := by
      rw [show (y - d) - y = -d by ring, abs_neg]
    rw [habs] at hcap
    dsimp only [shiftedWeight, major, base]
    calc
      capWeight eta R (y - d) * |f y| ^ 2 ≤
          (Real.exp (2 * eta * |d|) * capWeight eta R y) *
            |f y| ^ 2 :=
        mul_le_mul_of_nonneg_right hcap (sq_nonneg _)
      _ = Real.exp (2 * eta * |d|) *
          (capWeight eta R y * |f y| ^ 2) := by ring
  have hmajor : Integrable major := by
    simpa only [major, base] using
      hint.const_mul (Real.exp (2 * eta * |d|))
  have hshiftedMeas : AEStronglyMeasurable shiftedWeight volume := by
    dsimp only [shiftedWeight]
    exact (((capWeight_continuous eta R).comp
      (continuous_id.sub continuous_const)).mul
        (hf.abs.pow 2)).aestronglyMeasurable
  have hshifted : Integrable shiftedWeight := by
    refine Integrable.mono' hmajor hshiftedMeas ?_
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (capWeight_pos eta R (y - d)).le (sq_nonneg _))]
      exact hpoint y
  have htarget : Integrable (fun x : ℝ =>
      capWeight eta R x * |f (x + d)| ^ 2) := by
    have hcomp := hshifted.comp_add_right d
    simpa only [shiftedWeight, add_sub_cancel_right] using hcomp
  refine ⟨htarget, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x * |f (x + d)| ^ 2) =
        ∫ y : ℝ, shiftedWeight y := by
      have htrans := integral_add_right_eq_self (μ := volume) shiftedWeight d
      simpa only [shiftedWeight, add_sub_cancel_right] using htrans
    _ ≤ ∫ y : ℝ, major y := integral_mono hshifted hmajor hpoint
    _ = Real.exp (2 * eta * |d|) *
          ∫ x : ℝ, capWeight eta R x * |f x| ^ 2 := by
      rw [integral_const_mul]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
 theorem abs_intervalIntegral_unit_sq_le
    (q : ℝ → ℝ) (hq : Continuous q) :
    |∫ r in (0 : ℝ)..1, q r| ^ 2 ≤
      ∫ r in (0 : ℝ)..1, |q r| ^ 2 := by
  have hJ := (even_two.convexOn_pow :
      ConvexOn ℝ Set.univ (fun z : ℝ => z ^ 2)).map_set_average_le
    (μ := volume) (t := Set.Ioc (0 : ℝ) 1)
    (continuousOn_pow 2) isClosed_univ
    (by simp [Real.volume_Ioc]) (by simp [Real.volume_Ioc])
    (by simp) (hq.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (((continuous_pow 2).comp hq).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)
  have hμ : volume.real (Set.Ioc (0 : ℝ) 1) = 1 := by
    rw [Measure.real, Real.volume_Ioc]
    norm_num
  have hAvg_q :
      (⨍ r in Set.Ioc (0 : ℝ) 1, q r ∂volume) =
        ∫ r in (0 : ℝ)..1, q r := by
    rw [MeasureTheory.setAverage_eq, hμ]
    simp [intervalIntegral.integral_of_le zero_le_one]
  have hAvg_sq :
      (⨍ r in Set.Ioc (0 : ℝ) 1, q r ^ 2 ∂volume) =
        ∫ r in (0 : ℝ)..1, q r ^ 2 := by
    rw [MeasureTheory.setAverage_eq, hμ]
    simp [intervalIntegral.integral_of_le zero_le_one]
  rw [hAvg_q, hAvg_sq] at hJ
  simpa [sq_abs] using hJ
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem solution
    {eta R h : ℝ} (heta : 0 ≤ eta) {f : ℝ → ℝ}
    (hf : Continuous f)
    (hint : Integrable (fun x : ℝ =>
      capWeight eta R x * |f x| ^ 2)) :
    Integrable (fun x : ℝ => capWeight eta R x *
        |∫ r in (0 : ℝ)..1, f (x + r * h)| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |∫ r in (0 : ℝ)..1, f (x + r * h)| ^ 2) ≤
        Real.exp (2 * eta * |h|) *
          ∫ x : ℝ, capWeight eta R x * |f x| ^ 2 := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℝ × ℝ → ℝ := fun z =>
    capWeight eta R z.1 * |f (z.1 + z.2 * h)| ^ 2
  have hFcont : Continuous F := by
    dsimp only [F]
    exact ((capWeight_continuous eta R).comp continuous_fst).mul
      (((hf.comp (continuous_fst.add (continuous_snd.mul continuous_const))).abs).pow 2)
  have hFmeas : AEStronglyMeasurable F (volume.prod ν) :=
    hFcont.measurable.aestronglyMeasurable
  have hsections : ∀ᵐ r ∂ν,
      Integrable (fun x : ℝ => F (x, r)) volume := by
    rw [show ν = volume.restrict (Set.Ioc (0 : ℝ) 1) by rfl,
      ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun r _ =>
      (capWeight_shift_sq_integrable_and_integral_le
        (d := r * h) heta hf hint).1
  have hinnerMeas : AEStronglyMeasurable
      (fun r : ℝ => ∫ x : ℝ, ‖F (x, r)‖) ν := by
    simpa only [Function.comp_apply, Prod.swap_prod_mk] using
      hFmeas.prod_swap.norm.integral_prod_right'
  have hbase_nonneg : 0 ≤
      ∫ x : ℝ, capWeight eta R x * |f x| ^ 2 :=
    integral_nonneg fun x => mul_nonneg (capWeight_pos eta R x).le (sq_nonneg _)
  have hinnerBound : ∀ᵐ r ∂ν,
      ‖∫ x : ℝ, ‖F (x, r)‖‖ ≤
        Real.exp (2 * eta * |h|) *
          ∫ x : ℝ, capWeight eta R x * |f x| ^ 2 := by
    rw [show ν = volume.restrict (Set.Ioc (0 : ℝ) 1) by rfl,
      ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun r hr => by
      have hs := capWeight_shift_sq_integrable_and_integral_le
        (d := r * h) heta hf hint
      have hrabs : |r * h| ≤ |h| := by
        rw [abs_mul]
        nlinarith [abs_nonneg h, abs_of_nonneg (le_of_lt hr.1), hr.2]
      have hexp : Real.exp (2 * eta * |r * h|) ≤
          Real.exp (2 * eta * |h|) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hrabs (mul_nonneg (by norm_num) heta)
      have hFnorm : (∫ x : ℝ, ‖F (x, r)‖) =
          ∫ x : ℝ, capWeight eta R x * |f (x + r * h)| ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change ‖capWeight eta R x * |f (x + r * h)| ^ 2‖ =
            capWeight eta R x * |f (x + r * h)| ^ 2
          rw [Real.norm_eq_abs, abs_of_nonneg]
          exact mul_nonneg (capWeight_pos eta R x).le (sq_nonneg _)
      rw [hFnorm, Real.norm_eq_abs, abs_of_nonneg]
      · exact hs.2.trans (mul_le_mul_of_nonneg_right hexp hbase_nonneg)
      · exact integral_nonneg fun x =>
          mul_nonneg (capWeight_pos eta R x).le (sq_nonneg _)
  have hinnerInt : Integrable
      (fun r : ℝ => ∫ x : ℝ, ‖F (x, r)‖) ν := by
    refine Integrable.mono'
      (integrable_const
        (Real.exp (2 * eta * |h|) *
          ∫ x : ℝ, capWeight eta R x * |f x| ^ 2))
      hinnerMeas hinnerBound
  have hprod : Integrable F (volume.prod ν) :=
    (integrable_prod_iff' hFmeas).2 ⟨hsections, hinnerInt⟩
  let B : ℝ → ℝ := fun x => ∫ r, F (x, r) ∂ν
  have hBint : Integrable B volume := by
    exact hprod.integral_prod_left
  have hBpoint : ∀ x,
      B x = capWeight eta R x *
        ∫ r in (0 : ℝ)..1, |f (x + r * h)| ^ 2 := by
    intro x
    dsimp only [B, F, ν]
    rw [intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_const_mul]
  have hpoint : ∀ x,
      capWeight eta R x *
          |∫ r in (0 : ℝ)..1, f (x + r * h)| ^ 2 ≤ B x := by
    intro x
    rw [hBpoint]
    exact mul_le_mul_of_nonneg_left
      (abs_intervalIntegral_unit_sq_le
        (fun r => f (x + r * h)) (hf.comp (by fun_prop)))
      (capWeight_pos eta R x).le
  have htargetMeas : AEStronglyMeasurable
      (fun x : ℝ => capWeight eta R x *
        |∫ r in (0 : ℝ)..1, f (x + r * h)| ^ 2) volume := by
    have hi : Continuous (fun x : ℝ =>
        ∫ r in (0 : ℝ)..1, f (x + r * h)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x r : ℝ => f (x + r * h)) (by fun_prop) 0 1
    exact ((capWeight_continuous eta R).mul (hi.abs.pow 2)).aestronglyMeasurable
  have htargetInt : Integrable
      (fun x : ℝ => capWeight eta R x *
        |∫ r in (0 : ℝ)..1, f (x + r * h)| ^ 2) volume := by
    refine Integrable.mono' hBint htargetMeas ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact hpoint x
      · exact mul_nonneg (capWeight_pos eta R x).le (sq_nonneg _)
  refine ⟨htargetInt, (integral_mono htargetInt hBint hpoint).trans ?_⟩
  have hFubini : (∫ x : ℝ, B x) =
      ∫ r, ∫ x : ℝ, F (x, r) ∂volume ∂ν := by
    dsimp only [B]
    exact MeasureTheory.integral_integral_swap hprod
  rw [hFubini]
  have hsectionBound : ∀ᵐ r ∂ν,
      (∫ x : ℝ, F (x, r)) ≤
        Real.exp (2 * eta * |h|) *
          ∫ x : ℝ, capWeight eta R x * |f x| ^ 2 := by
    rw [show ν = volume.restrict (Set.Ioc (0 : ℝ) 1) by rfl,
      ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun r hr => by
      have hs := capWeight_shift_sq_integrable_and_integral_le
        (d := r * h) heta hf hint
      have hrabs : |r * h| ≤ |h| := by
        rw [abs_mul]
        nlinarith [abs_nonneg h, abs_of_nonneg (le_of_lt hr.1), hr.2]
      have hexp : Real.exp (2 * eta * |r * h|) ≤
          Real.exp (2 * eta * |h|) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hrabs (mul_nonneg (by norm_num) heta)
      exact hs.2.trans (mul_le_mul_of_nonneg_right hexp hbase_nonneg)
  have hsectionInt : Integrable (fun r => ∫ x, F (x, r) ∂volume) ν :=
    hprod.integral_prod_right
  let C : ℝ := Real.exp (2 * eta * |h|) *
    ∫ x : ℝ, capWeight eta R x * |f x| ^ 2
  calc
    (∫ r, ∫ x : ℝ, F (x, r) ∂volume ∂ν) ≤
        ∫ _r : ℝ, C ∂ν :=
      integral_mono_ae hsectionInt (integrable_const C)
        (by (exact hsectionBound))
    _ = C := by
      simp [ν, C]
    _ = Real.exp (2 * eta * |h|) *
          ∫ x : ℝ, capWeight eta R x * |f x| ^ 2 := rfl

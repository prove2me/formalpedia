-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.occupationDiscountAbsolutelyContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:34:53.260972+00:00
-- url     : https://prove2.me/submissions/3a2c08a1-a27b-412b-96d4-d43386c2391f

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_a5.hex_54.Thm_Renaud2019_Parisian_Bridges_occupationDiscountDerivative
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian Renaud2019.Parisian.Bridges
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hU : Measurable (fun t => U t ω)) (p q T : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hT : 0 ≤ T) :
    let A (t : ℝ) := (negativeOccupation U t.toNNReal ω).toReal
    let B (t : ℝ) := Real.exp (-q*t-p*A t)
    LipschitzOnWith ((p+q).toNNReal) B (Ici 0) ∧
    AbsolutelyContinuousOnInterval B 0 T := by
  classical
  dsimp only
  let A (t : ℝ) := (negativeOccupation U t.toNNReal ω).toReal
  let E (t : ℝ) := -q*t-p*A t
  let B (t : ℝ) := Real.exp (E t)
  let g (s : ℝ) := if 0 < s ∧ U s.toNNReal ω < 0 then (1:ℝ) else 0
  have hA (t : ℝ) : A t = ∫ s in (0:ℝ)..t,g s :=
    (occupationDiscountDerivative U ω hU p q).1 t
  have hm : Measurable g := Measurable.ite
    (measurableSet_Ioi.inter ((hU.comp measurable_real_toNNReal) measurableSet_Iio))
    measurable_const measurable_const
  have hb (s : ℝ) : ‖g s‖ ≤ 1 := by by_cases hs : 0 < s ∧ U s.toNNReal ω < 0 <;> simp [g,hs]
  have hi (s t : ℝ) : IntervalIntegrable g volume s t := by
    refine (intervalIntegrable_const (c := (1:ℝ)) (a := s) (b := t) (μ := volume)).mono_fun' hm.aestronglyMeasurable ?_
    exact ae_of_all _ (fun x => hb x)
  have hAl (s t : ℝ) : |A t-A s| ≤ |t-s| := by
    rw [hA t,hA s,intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 s)]
    simpa only [Real.norm_eq_abs,one_mul] using
      intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hb x)
  have hE (s : ℝ) (hs : 0 ≤ s) : E s ≤ 0 := by
    have H : 0 ≤ A s := ENNReal.toReal_nonneg
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hs).trans
      (mul_nonneg hp H))
  have hEl (s t : ℝ) : |E t-E s| ≤ (p+q)*|t-s| := by
    rw [show E t-E s = -q*(t-s)-p*(A t-A s) by unfold E; ring]
    calc
      _ ≤ |-q*(t-s)| + |p*(A t-A s)| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hq,abs_of_nonneg hp,add_mul]
        linarith [mul_le_mul_of_nonneg_left (hAl s t) hp]
  have he (u v : ℝ) (hu : u ≤ 0) (hv : v ≤ 0) : |Real.exp u-Real.exp v| ≤ |u-v| := by
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    have H := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.exp) (C := 1)
      (fun z hz => (Real.hasDerivAt_exp z).differentiableAt)
      (fun z (hz : z ∈ Iic (0:ℝ)) => by
        rw [Real.deriv_exp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr hz)
      (convex_Iic (0:ℝ)) hv hu
    simpa only [one_mul] using H
  have hB : LipschitzOnWith ((p+q).toNNReal) B (Ici 0) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t ht s hs
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (add_nonneg hp hq)]
    exact (he (E t) (E s) (hE t ht) (hE s hs)).trans (hEl s t)
  refine ⟨hB,?_⟩
  apply LipschitzOnWith.absolutelyContinuousOnInterval
  exact hB.mono (by rw [uIcc_of_le hT]; exact fun s hs => hs.1)

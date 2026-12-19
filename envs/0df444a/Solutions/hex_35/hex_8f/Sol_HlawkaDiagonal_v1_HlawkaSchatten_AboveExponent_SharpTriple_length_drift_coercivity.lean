-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.length_drift_coercivity
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:01:32.844484+00:00
-- url     : https://prove2.me/submissions/d5103afe-4eef-4217-8c7d-1e1390386818

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_28.hex_db.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveValues
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_10.hex_ba.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_entropy_length_drift
import Theorems.hex_d5.hex_60.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_actualReciprocalUpperCurve_drift_reserve
import Theorems.hex_a8.hex_a2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_criticalExponent_mem_drift_interval
import Theorems.hex_92.hex_8d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_initial_slope_strict
import Theorems.hex_22.hex_d6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_le_upperCurve
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The actual sharp reciprocal pays the strict scalar coefficient on the entire original interval. -/
private theorem sharpReciprocal_drift_coefficient {p : ℝ} (hp : criticalExponent < p)
    (hp4 : p ≤ (17 / 4 : ℝ)) :
    (19 / 69 : ℝ) * (1 / criticalExponent - 1 / p) *
      ((107 / 50 : ℝ) + (39 / 40) * ((271 / 100 : ℝ) + p)) <
      (1 - sharpReciprocal p) * (1 - (11 / 20) * (1 / criticalExponent - 1 / p)) := by
  let a := criticalExponent
  let h := 1 / a - 1 / p
  let C := (107 / 50 : ℝ) + (39 / 40) * ((271 / 100 : ℝ) + p)
  let delta := 1 - sharpReciprocal p
  have ha : 0 < a := by dsimp only [a]; linarith only [two_lt_criticalExponent]
  have hp0 : 0 < p := ha.trans hp
  have hh : 0 < h := sub_pos.mpr (one_div_lt_one_div_of_lt ha hp)
  have haLo : (5419 / 2000 : ℝ) < a := criticalExponent_mem_drift_interval.1
  have hC : 0 < C := by dsimp only [C]; linarith only [hp0]
  have hd : 0 < delta := sub_pos.mpr (sharpReciprocal_pos_and_lt_one hp).2
  have hh1 : h < 1 := by
    have hi : 1 / a < 1 := (div_lt_one ha).mpr (by dsimp only [a]; linarith [two_lt_criticalExponent])
    have hpInv := one_div_pos.mpr hp0
    dsimp only [h]
    linarith only [hi, hpInv]
  have hden : 0 < 1 - (11 / 20 : ℝ) * h := by nlinarith only [hh, hh1]
  change (19 / 69 : ℝ) * h * C < delta * (1 - (11 / 20 : ℝ) * h)
  by_cases hsmall : p ≤ (29 / 10 : ℝ)
  · have haInv : 1 / a < 1 / (5419 / 2000 : ℝ) :=
      one_div_lt_one_div_of_lt (by norm_num) haLo
    have hpInv : 1 / (29 / 10 : ℝ) ≤ 1 / p :=
      (one_div_le_one_div (by norm_num : (0 : ℝ) < 29 / 10) hp0).mpr hsmall
    have hcap : h < (1 / 40 : ℝ) := by
      dsimp only [h]
      norm_num at haInv hpInv ⊢
      linarith only [haInv, hpInv]
    have hCcap : C ≤ (107 / 50 : ℝ) + (39 / 40) * ((271 / 100 : ℝ) + 29 / 10) := by
      dsimp only [C]
      linarith only [hsmall]
    have hstrict : (19 / 69 : ℝ) * C < (549 / 250 : ℝ) * (1 - (11 / 20 : ℝ) * h) := by
      nlinarith only [hcap, hCcap]
    have hslope : (549 / 250 : ℝ) * h < delta := sharpReciprocal_initial_slope_strict hp
    calc
      _ = ((19 / 69 : ℝ) * C) * h := by ring
      _ < ((549 / 250 : ℝ) * (1 - (11 / 20 : ℝ) * h)) * h :=
        mul_lt_mul_of_pos_right hstrict hh
      _ = ((549 / 250 : ℝ) * h) * (1 - (11 / 20 : ℝ) * h) := by ring
      _ < _ := mul_lt_mul_of_pos_right hslope hden
  · have hp29 : (29 / 10 : ℝ) < p := lt_of_not_ge hsmall
    let y := p / (5419 / 2000 : ℝ) - 1
    have hph : p * h ≤ y := by
      have hi : 1 / a ≤ 1 / (5419 / 2000 : ℝ) :=
        ((one_div_le_one_div ha (by norm_num : (0 : ℝ) < 5419 / 2000)).mpr haLo.le)
      have hm := mul_le_mul_of_nonneg_left hi hp0.le
      have he : p * h = p * (1 / a) - 1 := by
        dsimp only [h]
        field_simp [hp0.ne']
        <;> ring
      rw [he]
      dsimp only [y]
      nlinarith only [hm]
    have hfactor : 0 ≤ p - (11 / 20 : ℝ) * y := by dsimp only [y]; linarith only [hp29]
    have hcurve : (19 / 69 : ℝ) * y * C <
        (p - (11 / 20 : ℝ) * y) * (1 - actualReciprocalUpperCurve p) :=
      actualReciprocalUpperCurve_drift_reserve hp29 hp4
    have hactual : 1 - actualReciprocalUpperCurve p ≤ delta := by
      have hl := sharpReciprocal_le_upperCurve hp hp4
      dsimp only [delta]
      linarith only [hl]
    have hm := hcurve.trans_le (mul_le_mul_of_nonneg_left hactual hfactor)
    have hleft : (19 / 69 : ℝ) * (p * h) * C ≤ (19 / 69 : ℝ) * y * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hph (by norm_num)) hC.le
    have hright : (p - (11 / 20 : ℝ) * y) * delta ≤
        (p - (11 / 20 : ℝ) * (p * h)) * delta :=
      mul_le_mul_of_nonneg_right (by linarith only [hph]) hd.le
    have hall := hleft.trans_lt (hm.trans_le hright)
    have hcancel : p * ((19 / 69 : ℝ) * h * C) < p * (delta * (1 - (11 / 20 : ℝ) * h)) := by
      convert! hall using 1 <;> ring
    exact (mul_lt_mul_iff_right₀ hp0).mp hcancel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Every input has the original strict 19/69 share, without a coordinate-type premise. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (hp4 : p ≤ (17 / 4 : ℝ)) (x : SharpTriple p) (i : Fin 3) :
    (19 / 69 : ℝ) *
      (inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (x.inputs 0) (x.inputs 1) (x.inputs 2) - 1) <
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x.inputs i) := by
  let h := 1 / criticalExponent - 1 / p
  let C := (107 / 50 : ℝ) + (39 / 40) * ((271 / 100 : ℝ) + p)
  let S := inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (x.inputs 0) (x.inputs 1) (x.inputs 2) - 1
  let delta := 1 - sharpReciprocal p
  have ha : 0 < criticalExponent := by linarith only [two_lt_criticalExponent]
  have hp0 : 0 < p := ha.trans hp
  have hh : 0 < h := sub_pos.mpr (one_div_lt_one_div_of_lt ha hp)
  have hC : 0 < C := by dsimp only [C]; linarith only [hp0]
  have hS : 0 < S := sub_pos.mpr x.input_sum_gt_one
  have hh1 : h < 1 := by
    have hi : 1 / criticalExponent < 1 := (div_lt_one ha).mpr (by linarith only [two_lt_criticalExponent])
    have hpInv := one_div_pos.mpr hp0
    dsimp only [h]
    linarith only [hi, hpInv]
  have hden : 0 < 1 - (11 / 20 : ℝ) * h := by nlinarith only [hh, hh1]
  have hA1 : delta * S ≤ h * C * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x.inputs i) / (1 - (11 / 20 : ℝ) * h) :=
    x.entropy_length_drift hp hp4 i
  have hpaid := (le_div_iff₀ hden).mp hA1
  have hstrict : (19 / 69 : ℝ) * h * C < delta * (1 - (11 / 20 : ℝ) * h) :=
    sharpReciprocal_drift_coefficient hp hp4
  have hm := mul_lt_mul_of_pos_right hstrict hS
  have hcancel : (h * C) * ((19 / 69 : ℝ) * S) < (h * C) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x.inputs i) := by
    nlinarith only [hm, hpaid]
  exact (mul_lt_mul_iff_right₀ (mul_pos hh hC)).mp hcancel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

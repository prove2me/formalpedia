-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.threePoint_entropySignMajorant_bound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:25:55.310095+00:00
-- url     : https://prove2.me/submissions/a7d801a7-b015-43c0-8431-d5548b74a187

import Definitions.hex_2d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyValues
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
import Theorems.hex_ff.hex_5d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_threeEntropy_bounds
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def signLog (z : ℝ) : ℝ := Real.log (2 * (1 - z) / z)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def signEntropy (z : ℝ) : ℝ := z * signLog z - Real.log (1 - z)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def signMajorant (k z : ℝ) : ℝ :=
  2 * z * (1 - z) * signLog z + (2 * z - 1) * k * (signEntropy z - 11 / 20)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def signSlope (k z : ℝ) : ℝ :=
  (2 - k) * (1 - 2 * z) * signLog z - 2 + 2 * k * (signEntropy z - 11 / 20)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def signSecond (k z : ℝ) : ℝ :=
  -4 * (1 - k) * signLog z - (2 - k) * (1 - 2 * z) / (z * (1 - z))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem signLog_hasDerivAt {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    HasDerivAt signLog (-1 / (z * (1 - z))) z := by
  have hd : 0 < 1 - z := sub_pos.mpr hz1
  have ha : 0 < 2 * (1 - z) / z := div_pos (by positivity) hz
  have hh := (((hasDerivAt_id z).const_sub 1).const_mul 2).div
    (hasDerivAt_id z) hz.ne'
  have hl := hh.log ha.ne'
  convert! hl using 1 <;> simp [signLog]
  all_goals field_simp [hz.ne', hd.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem signEntropy_hasDerivAt {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    HasDerivAt signEntropy (signLog z) z := by
  have hd : 0 < 1 - z := sub_pos.mpr hz1
  have hh := ((hasDerivAt_id z).mul (signLog_hasDerivAt hz hz1)).sub
    (((hasDerivAt_id z).const_sub 1).log hd.ne')
  convert! hh using 1 <;> simp [signEntropy]
  all_goals field_simp [hz.ne', hd.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem signMajorant_hasDerivAt (k : ℝ) {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    HasDerivAt (signMajorant k) (signSlope k z) z := by
  have hd : 0 < 1 - z := sub_pos.mpr hz1
  have ha := ((((hasDerivAt_id z).const_mul 2).mul
    ((hasDerivAt_id z).const_sub 1)).mul (signLog_hasDerivAt hz hz1))
  have hb := ((((hasDerivAt_id z).const_mul 2).sub_const 1).mul_const k).mul
    ((signEntropy_hasDerivAt hz hz1).sub_const (11 / 20))
  convert! ha.add hb using 1 <;> simp [signMajorant, signSlope]
  all_goals field_simp [hz.ne', hd.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem signSlope_hasDerivAt (k : ℝ) {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    HasDerivAt (signSlope k) (signSecond k z) z := by
  have hd : 0 < 1 - z := sub_pos.mpr hz1
  have ha := ((((hasDerivAt_id z).const_mul 2).const_sub 1).const_mul (2 - k)).mul
    (signLog_hasDerivAt hz hz1)
  have hb := ((signEntropy_hasDerivAt hz hz1).sub_const (11 / 20)).const_mul (2 * k)
  convert! (ha.sub_const 2).add hb using 1 <;> simp [signSlope, signSecond]
  all_goals field_simp [hz.ne', hd.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem signMajorant_concave {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    ConcaveOn ℝ (Ioo (0 : ℝ) (1 / 2)) (signMajorant k) := by
  have hdomain {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 2)) : z < 1 := by linarith only [hz.2]
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioo 0 (1 / 2))
    (fun z hz => (signMajorant_hasDerivAt k hz.1 (hdomain hz)).continuousAt.continuousWithinAt)
    (fun z hz => (signMajorant_hasDerivAt k (interior_subset hz).1
      (hdomain (interior_subset hz))).hasDerivWithinAt)
    (fun z hz => (signSlope_hasDerivAt k (interior_subset hz).1
      (hdomain (interior_subset hz))).hasDerivWithinAt) ?_
  intro z hz
  have hz' : z ∈ Ioo (0 : ℝ) (1 / 2) := interior_subset hz
  have hden : 0 < z * (1 - z) := mul_pos hz'.1 (sub_pos.mpr (hdomain hz'))
  have hlog : 0 ≤ signLog z := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hz'.1).mpr
    linarith only [hz'.2]
  have hkdiff : 0 ≤ 1 - k := sub_nonneg.mpr hk1
  have hkdiff2 : 0 ≤ 2 - k := by linarith only [hk1]
  have hzdiff : 0 ≤ 1 - 2 * z := by linarith only [hz'.2]
  have ha : 0 ≤ 4 * (1 - k) * signLog z := by positivity
  have hb : 0 ≤ (2 - k) * (1 - 2 * z) / (z * (1 - z)) := by positivity
  dsimp only [signSecond]
  linarith only [ha, hb]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem signMajorant_tangent {k t z : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) (hz : z ∈ Ioo (0 : ℝ) (1 / 2)) :
    signMajorant k z ≤ signMajorant k t + (z - t) * signSlope k t := by
  have hc := signMajorant_concave hk0 hk1
  have ht1 : t < 1 := by linarith only [ht.2]
  have hd := signMajorant_hasDerivAt k ht.1 ht1
  rcases lt_trichotomy z t with h | h | h
  · have hs := hc.le_slope_of_hasDerivAt hz ht h hd
    rw [slope_def_field] at hs
    have hm := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    nlinarith only [hm]
  · subst z
    simp
  · have hs := hc.slope_le_of_hasDerivAt ht hz h hd
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    nlinarith only [hm]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem signMajorant_of_tangent_endpoints {k t : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2))
    (hleft : signMajorant k t - t * signSlope k t ≤ (33 / 50 : ℝ))
    (hright : signMajorant k t + (1 / 2 - t) * signSlope k t ≤ (33 / 50 : ℝ))
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 2)) : signMajorant k z ≤ (33 / 50 : ℝ) := by
  have htan := signMajorant_tangent hk0 hk1 ht hz
  by_cases hd : 0 ≤ signSlope k t
  · have hm := mul_nonneg (sub_nonneg.mpr hz.2.le) hd
    nlinarith only [htan, hright, hm]
  · have hm := mul_nonpos_of_nonneg_of_nonpos hz.1.le (le_of_not_ge hd)
    nlinarith only [htan, hleft, hm]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem fixed_signLog_bounds :
    ((2018 / 1000 : ℝ) ≤ signLog (21 / 100) ∧ signLog (21 / 100) ≤ 2019 / 1000) ∧
    ((235 / 1000 : ℝ) ≤ -Real.log (1 - 21 / 100) ∧
      -Real.log (1 - 21 / 100) ≤ 236 / 1000) ∧
    ((1958 / 1000 : ℝ) ≤ signLog (22 / 100) ∧ signLog (22 / 100) ≤ 1960 / 1000) ∧
    ((248 / 1000 : ℝ) ≤ -Real.log (1 - 22 / 100) ∧
      -Real.log (1 - 22 / 100) ≤ 249 / 1000) := by
  have h21lo := Real.sum_range_le_log_div (x := (37 / 121 : ℝ)) (by norm_num) (by norm_num) 15
  have h21hi := Real.log_div_le_sum_range_add (x := (37 / 121 : ℝ)) (by norm_num) (by norm_num) 15
  have h22lo := Real.sum_range_le_log_div (x := (17 / 61 : ℝ)) (by norm_num) (by norm_num) 15
  have h22hi := Real.log_div_le_sum_range_add (x := (17 / 61 : ℝ)) (by norm_num) (by norm_num) 15
  have hm21lo := Real.sum_range_le_log_div (x := (21 / 179 : ℝ)) (by norm_num) (by norm_num) 15
  have hm21hi := Real.log_div_le_sum_range_add (x := (21 / 179 : ℝ)) (by norm_num) (by norm_num) 15
  have hm22lo := Real.sum_range_le_log_div (x := (11 / 89 : ℝ)) (by norm_num) (by norm_num) 15
  have hm22hi := Real.log_div_le_sum_range_add (x := (11 / 89 : ℝ)) (by norm_num) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at h21lo h21hi h22lo h22hi hm21lo hm21hi hm22lo hm22hi
  have he21 : signLog (21 / 100 : ℝ) = 2 * Real.log 2 + Real.log (79 / 42 : ℝ) := by
    unfold signLog
    rw [show (2 * (1 - 21 / 100) / (21 / 100) : ℝ) = (2 : ℝ) ^ 2 * (79 / 42) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have he22 : signLog (22 / 100 : ℝ) = 2 * Real.log 2 + Real.log (39 / 22 : ℝ) := by
    unfold signLog
    rw [show (2 * (1 - 22 / 100) / (22 / 100) : ℝ) = (2 : ℝ) ^ 2 * (39 / 22) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hem21 : -Real.log (1 - 21 / 100 : ℝ) = Real.log (100 / 79 : ℝ) := by
    rw [show (1 - 21 / 100 : ℝ) = (100 / 79 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hem22 : -Real.log (1 - 22 / 100 : ℝ) = Real.log (50 / 39 : ℝ) := by
    rw [show (1 - 22 / 100 : ℝ) = (50 / 39 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  rw [he21, he22, hem21, hem22]
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  constructor
  · constructor <;> linarith only [h21lo, h21hi, h2lo, h2hi]
  constructor
  · constructor <;> linarith only [hm21lo, hm21hi]
  constructor
  · constructor <;> linarith only [h22lo, h22hi, h2lo, h2hi]
  · constructor <;> linarith only [hm22lo, hm22hi]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem signMajorant_endpoints {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 2)) :
    signMajorant (10 / 27) z ≤ (33 / 50 : ℝ) ∧
      signMajorant (4 / 17) z ≤ (33 / 50 : ℝ) := by
  obtain ⟨h21, hm21, h22, hm22⟩ := fixed_signLog_bounds
  constructor
  · apply signMajorant_of_tangent_endpoints (t := (21 / 100 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ hz
    all_goals dsimp only [signMajorant, signSlope, signEntropy]
    all_goals norm_num
    all_goals nlinarith only [h21.1, h21.2, hm21.1, hm21.2]
  · apply signMajorant_of_tangent_endpoints (t := (22 / 100 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ hz
    all_goals dsimp only [signMajorant, signSlope, signEntropy]
    all_goals norm_num
    all_goals nlinarith only [h22.1, h22.2, hm22.1, hm22.2]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem signEntropy_bounds {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    0 ≤ signEntropy z ∧ signEntropy z ≤ Real.log 3 := by
  let r : Fin 3 → ℝ := ![z / 2, z / 2, 1 - z]
  have hr : ∀ i, 0 ≤ r i := by
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, r] <;> linarith only [hz, hz1]
  have hs : ∑ i, r i = 1 := by norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, r, Fin.sum_univ_three]
  have hlogz : Real.log (2 * (1 - z) / z) =
      Real.log 2 + Real.log (1 - z) - Real.log z := by
    rw [Real.log_div (mul_pos (by norm_num) (sub_pos.mpr hz1)).ne' hz.ne',
      Real.log_mul (by norm_num) (sub_pos.mpr hz1).ne']
  have hloghalf : Real.log (z / 2) = Real.log z - Real.log 2 :=
    Real.log_div hz.ne' (by norm_num)
  have he : threeEntropy r = signEntropy z := by
    simp only [threeEntropy, Fin.sum_univ_three]
    change Real.negMulLog (z / 2) + Real.negMulLog (z / 2) +
      Real.negMulLog (1 - z) = signEntropy z
    dsimp only [Real.negMulLog, signEntropy, signLog]
    rw [hlogz, hloghalf]
    ring
  rw [← he]
  exact threeEntropy_bounds r hr hs
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem signMajorant_large {k z : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ (10 / 27 : ℝ))
    (hz : (1 / 2 : ℝ) ≤ z) (hz1 : z < 1) : signMajorant k z ≤ (33 / 50 : ℝ) := by
  have hz0 : 0 < z := by linarith only [hz]
  have harg : 0 < 2 * (1 - z) / z := div_pos (by linarith only [hz1]) hz0
  have hratio : 2 * (1 - z) / z ≤ (2 : ℝ) :=
    (div_le_iff₀ hz0).mpr (by linarith only [hz])
  have hZ : signLog z ≤ Real.log 2 := Real.log_le_log harg hratio
  have hzdiff : 0 ≤ 1 - z := (sub_pos.mpr hz1).le
  have hznonneg : 0 ≤ z := hz0.le
  have hcoeff0 : 0 ≤ 2 * z * (1 - z) := by positivity
  have hcoeff1 : 2 * z * (1 - z) ≤ (1 / 2 : ℝ) := by
    nlinarith only [sq_nonneg (z - 1 / 2)]
  have hfirst : 2 * z * (1 - z) * signLog z ≤ (1 / 2 : ℝ) * Real.log 2 :=
    (mul_le_mul_of_nonneg_left hZ hcoeff0).trans
      (mul_le_mul_of_nonneg_right hcoeff1 (Real.log_nonneg (by norm_num)))
  have hH := (signEntropy_bounds hz0 hz1).2
  have hshift : signEntropy z - 11 / 20 ≤ (11 / 20 : ℝ) := by
    linarith only [hH, Real.log_three_lt_d9]
  have htwo : 0 ≤ 2 * z - 1 := by linarith only [hz]
  have hcoef0 : 0 ≤ (2 * z - 1) * k := by positivity
  have hcoef1 : (2 * z - 1) * k ≤ (10 / 27 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right (show 2 * z - 1 ≤ (1 : ℝ) by linarith only [hz1]) hk0
    nlinarith only [hm, hk1]
  have hsecond : (2 * z - 1) * k * (signEntropy z - 11 / 20) ≤ (10 / 27 : ℝ) * (11 / 20) :=
    (mul_le_mul_of_nonneg_left hshift hcoef0).trans
      (mul_le_mul_of_nonneg_right hcoef1 (by norm_num))
  dsimp only [signMajorant]
  linarith only [hfirst, hsecond, Real.log_two_lt_d9]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
/-- The exact original scalar first-moment envelope on its full open mass chart. -/
theorem _root_.solution {p z : ℝ}
    (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4)) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    2 * z * (1 - z) * Real.log (2 * (1 - z) / z) +
      (2 * z - 1) * (z * Real.log (2 * (1 - z) / z) - Real.log (1 - z) - 11 / 20) / p ≤
        (33 / 50 : ℝ) := by
  have hp0 : 0 < p := by linarith only [hp.1]
  have hk0 : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hklo : (4 / 17 : ℝ) ≤ 1 / p :=
    (le_div_iff₀ hp0).mpr (by nlinarith only [hp.2])
  have hkhi : 1 / p ≤ (10 / 27 : ℝ) :=
    (div_le_iff₀ hp0).mpr (by nlinarith only [hp.1])
  have hmain : signMajorant (1 / p) z ≤ (33 / 50 : ℝ) := by
    by_cases hzsmall : z < (1 / 2 : ℝ)
    · obtain ⟨hlo, hhi⟩ := signMajorant_endpoints ⟨hz.1, hzsmall⟩
      by_cases hcoef : 0 ≤ (2 * z - 1) * (signEntropy z - 11 / 20)
      · have hm := mul_le_mul_of_nonneg_left hkhi hcoef
        dsimp only [signMajorant] at hlo ⊢
        nlinarith only [hlo, hm]
      · have hm := mul_le_mul_of_nonpos_left hklo (le_of_not_ge hcoef)
        dsimp only [signMajorant] at hhi ⊢
        nlinarith only [hhi, hm]
    · exact signMajorant_large hk0 hkhi (le_of_not_gt hzsmall) hz.2
  convert! hmain using 1 <;> dsimp only [signMajorant, signLog, signEntropy]
  all_goals ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.lpNorm_finTwo_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:25:46.645125+00:00
-- url     : https://prove2.me/submissions/7002d664-1447-4be3-b411-d204a8c1e4dd

import Definitions.hex_44.hex_6d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_PlaneKernel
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
import Theorems.hex_5a.hex_93.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_hasDerivAt_planePhi
import Theorems.hex_d0.hex_ab.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_hasDerivAt_planeSlope
import Theorems.hex_47.hex_8b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_integrable_planeDensity_abs
import Theorems.hex_66.hex_e0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tendsto_planePhi_sub_mul_planeSlope_atTop
import Theorems.hex_43.hex_56.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tendsto_planeSlope_atTop
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory Set Filter
open scoped Topology
private theorem density_neg (p t : ℝ) : planeDensity p (-t) = planeDensity p t := by
  simp only [planeDensity, abs_neg]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory Set Filter
open scoped Topology
private noncomputable def rightPrimitive (p r t : ℝ) : ℝ :=
  ((t - r) * planeSlope p t - planePhi p t) / 2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory Set Filter
open scoped Topology
private theorem rightPrimitive_deriv {p : ℝ} (hp : 2 < p) (r t : ℝ) :
    HasDerivAt (rightPrimitive p r) ((t - r) * planeDensity p t) t := by
  have hd := ((((hasDerivAt_id t).sub_const r).mul (hasDerivAt_planeSlope hp t)).sub
    (hasDerivAt_planePhi hp t)).div_const 2
  convert! hd using 1
  simp only [id_eq]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory Set Filter
open scoped Topology
private theorem rightPrimitive_limit {p : ℝ} (hp : 2 < p) (r : ℝ) :
    Tendsto (rightPrimitive p r) atTop (𝓝 (-r / 2)) := by
  have hf : rightPrimitive p r = fun t : ℝ =>
      (-(planePhi p t - t * planeSlope p t) - r * planeSlope p t) / 2 := by
    funext t
    unfold rightPrimitive
    ring
  rw [hf]
  have h := ((tendsto_planePhi_sub_mul_planeSlope_atTop hp).neg.sub
    ((tendsto_planeSlope_atTop hp).const_mul r)).div_const 2
  simpa only [neg_zero, mul_one, zero_sub] using h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory Set Filter
open scoped Topology
private theorem right_moment {p : ℝ} (hp : 2 < p) (r : ℝ) :
    (∫ t in Ioi r, (t - r) * planeDensity p t) = (planePhi p r - r) / 2 := by
  have hi0 : IntegrableOn (fun t : ℝ => |r - t| * planeDensity p t) (Ioi r) := by
    simpa only [mul_one] using (integrable_planeDensity_abs hp r 1).integrableOn
  have hi : IntegrableOn (fun t : ℝ => (t - r) * planeDensity p t) (Ioi r) := by
    refine hi0.congr_fun ?_ measurableSet_Ioi
    intro t ht
    change |r - t| * planeDensity p t = (t - r) * planeDensity p t
    rw [abs_of_neg (sub_neg.mpr ht)]
    ring
  calc
    (∫ t in Ioi r, (t - r) * planeDensity p t) =
        -r / 2 - rightPrimitive p r r :=
      integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun t _ => rightPrimitive_deriv hp r t) hi (rightPrimitive_limit hp r)
    _ = _ := by unfold rightPrimitive; ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory Set Filter
open scoped Topology
private theorem density_integrable {p : ℝ} (hp : 2 < p) : Integrable (planeDensity p) := by
  simpa only [mul_zero, sub_zero, abs_one, one_mul] using
    (integrable_planeDensity_abs hp 1 0)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory Set Filter
open scoped Topology
private theorem right_mass {p : ℝ} (hp : 2 < p) :
    (∫ t in Ioi (0 : ℝ), planeDensity p t) = 1 / 2 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => planeSlope p s / 2)
      (planeDensity p t) t := by
    convert! (hasDerivAt_planeSlope hp t).div_const 2 using 1; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun t _ => hd t) (density_integrable hp).integrableOn
    ((tendsto_planeSlope_atTop hp).div_const 2)
  simpa [planeSlope] using h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory Set Filter
open scoped Topology
private theorem density_mass {p : ℝ} (hp : 2 < p) :
    (∫ t : ℝ, planeDensity p t) = 1 := by
  have hl : (∫ t in Iic (0 : ℝ), planeDensity p t) = 1 / 2 := by
    calc
      (∫ t in Iic (0 : ℝ), planeDensity p t) =
          ∫ t in Iic (0 : ℝ), planeDensity p (-t) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t _
        change planeDensity p t = planeDensity p (-t)
        rw [density_neg]
      _ = ∫ t in Ioi (0 : ℝ), planeDensity p t := by
        simpa only [neg_zero] using integral_comp_neg_Iic 0 (planeDensity p)
      _ = 1 / 2 := right_mass hp
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (density_integrable hp).integrableOn (density_integrable hp).integrableOn,
    hl, right_mass hp]
  norm_num
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory Set Filter
open scoped Topology
private theorem absolute_moment {p : ℝ} (hp : 2 < p) (r : ℝ) :
    (∫ t : ℝ, |r - t| * planeDensity p t) = planePhi p r := by
  have hi : Integrable (fun t : ℝ => |r - t| * planeDensity p t) := by
    simpa only [mul_one] using integrable_planeDensity_abs hp r 1
  have hr : (∫ t in Ioi r, |r - t| * planeDensity p t) =
      (planePhi p r - r) / 2 := by
    calc
      (∫ t in Ioi r, |r - t| * planeDensity p t) =
          ∫ t in Ioi r, (t - r) * planeDensity p t := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change |r - t| * planeDensity p t = (t - r) * planeDensity p t
        rw [abs_of_neg (sub_neg.mpr ht)]
        ring
      _ = _ := right_moment hp r
  have hl : (∫ t in Iic r, |r - t| * planeDensity p t) =
      (planePhi p r + r) / 2 := by
    calc
      (∫ t in Iic r, |r - t| * planeDensity p t) =
          ∫ t in Iic r, ((-t) + r) * planeDensity p (-t) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t ht
        change |r - t| * planeDensity p t = (-t + r) * planeDensity p (-t)
        rw [density_neg, abs_of_nonneg (sub_nonneg.mpr ht)]
        ring
      _ = ∫ t in Ioi (-r), (t + r) * planeDensity p t :=
        integral_comp_neg_Iic r (fun t : ℝ => (t + r) * planeDensity p t)
      _ = (planePhi p (-r) + r) / 2 := by
        simpa only [sub_neg_eq_add] using right_moment hp (-r)
      _ = _ := by simp only [planePhi, abs_neg]
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := r),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn,
    hl, hr]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory Set Filter
open scoped Topology
private theorem norm_slice (p r : ℝ) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (![r, 1] : Fin 2 → ℝ) = planePhi p r := by
  simp [_root_.HlawkaSchatten.DiagonalConstruction.lpNorm, planePhi, Fin.sum_univ_two, Real.norm_eq_abs, add_comm]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory Set Filter
open scoped Topology
private theorem norm_axis {p : ℝ} (hp : 0 < p) (x : ℝ) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (![x, 0] : Fin 2 → ℝ) = |x| := by
  calc
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (![x, 0] : Fin 2 → ℝ) = (|x| ^ p) ^ (1 / p) := by
      simp [_root_.HlawkaSchatten.DiagonalConstruction.lpNorm, Fin.sum_univ_two, Real.norm_eq_abs, hp.ne']
    _ = |x| := by
      rw [← Real.rpow_mul (abs_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory Set Filter
open scoped Topology
theorem _root_.solution {p : ℝ} (hp : 2 < p) (x y : ℝ) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (![x, y] : Fin 2 → ℝ) =
      ∫ t : ℝ, |x - t * y| * planeDensity p t := by
  have hp0 : 0 < p := by linarith
  by_cases hy : y = 0
  · subst y
    simp only [mul_zero, sub_zero]
    rw [integral_const_mul, density_mass hp, mul_one, norm_axis hp0]
  · have hv : (![x, y] : Fin 2 → ℝ) = y • (![x / y, 1] : Fin 2 → ℝ) := by
      ext i
      fin_cases i <;> simp [smul_eq_mul, hy, div_eq_mul_inv, mul_left_comm]
    have hf : (fun t : ℝ => |x - t * y| * planeDensity p t) =
        fun t : ℝ => |y| * (|x / y - t| * planeDensity p t) := by
      funext t
      have ha : |x - t * y| = |y| * |x / y - t| := by
        rw [← abs_mul]
        congr 1
        field_simp [hy]
      rw [ha]
      ring
    rw [hf, integral_const_mul, absolute_moment hp (x / y), hv, lpNorm_smul hp0, norm_slice]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

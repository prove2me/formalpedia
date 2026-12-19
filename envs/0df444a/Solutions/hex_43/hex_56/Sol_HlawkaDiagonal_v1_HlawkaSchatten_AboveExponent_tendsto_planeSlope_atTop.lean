-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.tendsto_planeSlope_atTop
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:14:03.701256+00:00
-- url     : https://prove2.me/submissions/5d72a4c6-5d7d-4674-83a2-045bf1cc0d0c

import Definitions.hex_44.hex_6d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_PlaneKernel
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
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Filter
open scoped Topology
private theorem plane_base_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ => 1 + |t| ^ p) atTop atTop := by
  have h : Tendsto (fun t : ℝ => 1 + t ^ p) atTop atTop :=
    tendsto_atTop_mono (fun t => by linarith) (tendsto_rpow_atTop hp)
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [abs_of_pos ht]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Filter
open scoped Topology
private theorem planeSlope_positive {p t : ℝ} (hp : 2 < p) (ht : 0 < t) :
    planeSlope p t = (1 - (1 + |t| ^ p)⁻¹) ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  let B := 1 + t ^ p
  let q := 1 - 1 / p
  have hB : 0 < B := by dsimp [B]; positivity
  have hj : t ^ (p - 2) * t = t ^ (p - 1) := by
    rw [← Real.rpow_add_one ht.ne']
    congr 1
    ring
  have hb : B ^ (1 / p - 1) = (B ^ q)⁻¹ := by
    rw [← Real.rpow_neg hB.le]
    congr 1
    dsimp [q]
    ring
  have he : p * q = p - 1 := by dsimp [q]; field_simp [hp0.ne']
  have hf : 1 - B⁻¹ = t ^ p / B := by
    calc
      _ = (B - 1) / B := by field_simp [hB.ne']
      _ = _ := by dsimp [B]; ring
  have hright : (1 - B⁻¹) ^ q = t ^ (p - 1) * (B ^ q)⁻¹ := by
    rw [hf, Real.div_rpow (Real.rpow_nonneg ht.le p) hB.le,
      ← Real.rpow_mul ht.le, he, div_eq_mul_inv]
  unfold planeSlope
  rw [abs_of_pos ht]
  change (t ^ (p - 2) * t) * B ^ (1 / p - 1) = (1 - B⁻¹) ^ q
  rw [hj, hb]
  exact hright.symm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Filter
open scoped Topology
theorem _root_.solution {p : ℝ} (hp : 2 < p) :
    Tendsto (planeSlope p) atTop (𝓝 1) := by
  have hb := plane_base_atTop (p := p) (by linarith : 0 < p)
  have h := (tendsto_const_nhds.sub hb.inv_tendsto_atTop).rpow_const
    (p := 1 - 1 / p) (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))
  have hh : Tendsto (fun t : ℝ =>
      (1 - (1 + |t| ^ p)⁻¹) ^ (1 - 1 / p)) atTop (𝓝 1) := by simpa using h
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [planeSlope_positive hp ht]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.column_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:39:54.22706+00:00
-- url     : https://prove2.me/submissions/fce77238-6f15-41e2-91f8-062a6f56d3ba

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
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
import Theorems.hex_a5.hex_eb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_hlawka_finTwo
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
private def dropCoordinate (m : Fin 3) (v : Fin 3 → ℝ) : Fin 2 → ℝ :=
  fun j => v (m.succAbove j)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem drop_add (m : Fin 3) (v w : Fin 3 → ℝ) :
    dropCoordinate m (v + w) = dropCoordinate m v + dropCoordinate m w := rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem norm_drop {p : ℝ} (hp : 0 < p) (m : Fin 3) (v : Fin 3 → ℝ)
    (hv : v m = 0) : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (dropCoordinate m v) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v := by
  unfold _root_.HlawkaSchatten.DiagonalConstruction.lpNorm dropCoordinate
  congr 1
  rw [Fin.sum_univ_succAbove (fun i : Fin 3 => ‖v i‖ ^ p) m, hv, norm_zero,
    Real.zero_rpow hp.ne', zero_add]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem zero_column_hlawka {p : ℝ} (hp : 2 < p) (m : Fin 3)
    (a b c : Fin 3 → ℝ) (ha : a m = 0) (hb : b m = 0) (hc : c m = 0) :
    pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c ≤
      inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (a + b + c) := by
  have hp0 : 0 < p := by linarith
  have h := hlawka_finTwo hp (dropCoordinate m a) (dropCoordinate m b) (dropCoordinate m c)
  simp only [pairSizeSum, inputSizeSum, ← drop_add] at h
  rw [norm_drop hp0 m (a + b) (by simp [ha, hb]),
    norm_drop hp0 m (a + c) (by simp [ha, hc]),
    norm_drop hp0 m (b + c) (by simp [hb, hc]),
    norm_drop hp0 m a ha, norm_drop hp0 m b hb, norm_drop hp0 m c hc,
    norm_drop hp0 m (a + b + c) (by simp [ha, hb, hc])] at h
  exact h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) (m : Fin 3) : ∃ i : Fin 3, X.inputs i m ≠ 0 := by
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  by_contra h
  push_neg at h
  have hplane := zero_column_hlawka hp2 m (X.inputs 0) (X.inputs 1) (X.inputs 2)
    (h 0) (h 1) (h 2)
  have ht : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs 0 + X.inputs 1 + X.inputs 2) = 1 := by
    simpa only [stationarityTotal, Fin.sum_univ_three] using X.total_one
  rw [ht] at hplane
  have heq := X.cost_eq
  rw [X.total_one] at heq
  have hpos : 0 < (1 - sharpReciprocal p) *
      (inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) - 1) :=
    mul_pos (sub_pos.mpr (sharpReciprocal_pos_and_lt_one hp).2)
      (sub_pos.mpr X.input_sum_gt_one)
  nlinarith only [hplane, heq, hpos]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

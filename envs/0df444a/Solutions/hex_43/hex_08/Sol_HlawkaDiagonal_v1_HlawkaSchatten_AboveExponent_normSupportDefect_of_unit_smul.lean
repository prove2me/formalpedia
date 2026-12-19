-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.normSupportDefect_of_unit_smul
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:37:52.140343+00:00
-- url     : https://prove2.me/submissions/439e902d-c6e9-4c5c-ac98-8a69c15f15ed

import Definitions.hex_33.hex_51.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Costs
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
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
import Theorems.hex_9e.hex_1e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_eq_normalized
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem physical_unit_norm {p : ℝ} (X : Fin 3 → ℝ) (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p X = 1 := by
  change _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X ^ (1 / p) = 1
  rw [hXp, Real.one_rpow]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
theorem _root_.solution {p n m : ℝ} (hp : 2 < p)
    (hn : 0 < n) (hm : 0 < m) (X Y : Fin 3 → ℝ)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1) :
    normSupportDefect p (n • X) (m • Y) = n * (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X) := by
  have hX1 := physical_unit_norm X hXp
  have hY1 := physical_unit_norm Y hYp
  have hnx : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (n • X) = n := by
    rw [lpNorm_smul (by linarith : 0 < p), hX1, abs_of_pos hn, mul_one]
  have hmy : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (m • Y) = m := by
    rw [lpNorm_smul (by linarith : 0 < p), hY1, abs_of_pos hm, mul_one]
  rw [normSupportDefect_eq_normalized hp (n • X) (m • Y)
    (by rw [hnx]; exact hn) (by rw [hmy]; exact hm), hnx, hmy]
  have hXeq : (fun i => (n • X) i / n) = X := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_cancel_left₀ (X i) hn.ne'
  have hYeq : (fun i => (m • Y) i / m) = Y := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_cancel_left₀ (Y i) hm.ne'
  rw [hXeq, hYeq]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

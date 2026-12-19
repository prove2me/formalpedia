-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.sharpReciprocal_le_reciprocalCyclic
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:25:37.304669+00:00
-- url     : https://prove2.me/submissions/0c0605f4-fecc-416a-a3e7-a061929f7ca6

import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_b1.hex_33.Def_HlawkaSchatten_DiagonalConstruction_CyclicWitness
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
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
import Theorems.hex_cb.hex_0b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_le_gapQuotient
import Theorems.hex_96.hex_93.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_cyclic_maximum_attained
import Theorems.hex_7f.hex_fa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_cyclic_pairGapSum
import Theorems.hex_6a.hex_78.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_cyclic_tripleGap
import Theorems.hex_c1.hex_dc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_one_le_cyclicConstant
import Theorems.hex_da.hex_da.Thm_HlawkaSchatten_DiagonalConstruction_cyclic_denominator_pos
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- An attained cyclic ratio supplies a trial, without selecting a maximizing branch. -/
theorem _root_.solution {p : ℝ} (hp : 1 < p) :
    sharpReciprocal p ≤ 1 / _root_.HlawkaSchatten.DiagonalConstruction.cyclicConstant p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hK : 0 < _root_.HlawkaSchatten.DiagonalConstruction.cyclicConstant p := zero_lt_one.trans_le (one_le_cyclicConstant hp)
  obtain ⟨t, ht, hR⟩ := cyclic_maximum_attained hp
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hden := _root_.HlawkaSchatten.DiagonalConstruction.cyclic_denominator_pos hp ht0
  have hd : 0 < _root_.HlawkaSchatten.pairGapSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX t) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicY t) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicZ t) := by
    rw [cyclic_pairGapSum ht0]
    exact hden
  have he : _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX t) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicY t) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicZ t) =
      _root_.HlawkaSchatten.DiagonalConstruction.cyclicConstant p * _root_.HlawkaSchatten.pairGapSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX t) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicY t) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicZ t) := by
    rw [cyclic_tripleGap hp0 ht0, cyclic_pairGapSum ht0]
    exact (div_eq_iff hden.ne').mp hR
  have htpos : 0 < _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX t) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicY t) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicZ t) := by
    rw [he]
    exact mul_pos hK hd
  have hq : gapQuotient p (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX t) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicY t) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicZ t) = 1 / _root_.HlawkaSchatten.DiagonalConstruction.cyclicConstant p := by
    unfold gapQuotient
    apply (div_eq_div_iff htpos.ne' hK.ne').mpr
    nlinarith only [he]
  rw [← hq]
  exact sharpReciprocal_le_gapQuotient hp _ _ _ htpos
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

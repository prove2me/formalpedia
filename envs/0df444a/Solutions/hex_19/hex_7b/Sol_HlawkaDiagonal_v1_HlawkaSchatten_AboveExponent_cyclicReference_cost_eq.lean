-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.cyclicReference_cost_eq
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:38:03.148112+00:00
-- url     : https://prove2.me/submissions/29f659e9-5bff-4b8c-b8f1-dab604dc159a

import Definitions.hex_5d.hex_45.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_CostValues
import Definitions.hex_89.hex_6e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_ReferenceData
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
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
import Theorems.hex_cf.hex_f2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicReference_norms

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
private theorem pair_size_eq_sum (p : ℝ) (X : Fin 3 → Fin 3 → ℝ) :
    pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) = ∑ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i) := by
  have h0 : stationarityPair X 0 = X 1 + X 2 := by
    ext m
    simp [stationarityPair, stationarityTotal, Fin.sum_univ_three] <;> ring
  have h1 : stationarityPair X 1 = X 0 + X 2 := by
    ext m
    simp [stationarityPair, stationarityTotal, Fin.sum_univ_three] <;> ring
  have h2 : stationarityPair X 2 = X 0 + X 1 := by
    ext m
    simp [stationarityPair, stationarityTotal, Fin.sum_univ_three] <;> ring
  rw [Fin.sum_univ_three, h0, h1, h2]
  unfold pairSizeSum
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
theorem _root_.solution {p tau : ℝ} (hp : 2 < p) (ell : ℝ)
    (ht : tau ∈ Ioo (1 / 2 : ℝ) 1) (hcost : cyclicCostPerInput p ell tau = 0) :
    pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (cyclicReference p tau 0) (cyclicReference p tau 1)
        (cyclicReference p tau 2) =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (cyclicReference p tau 0)
        (cyclicReference p tau 1) (cyclicReference p tau 2) +
      ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal (cyclicReference p tau)) := by
  rcases cyclicReference_norms hp ht with ⟨hc, _hn, _hP, _htotal, hT, hn, hP⟩
  have hsumN : inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (cyclicReference p tau 0)
      (cyclicReference p tau 1) (cyclicReference p tau 2) =
      3 * cyclicReferenceInputLength p tau := by
    unfold inputSizeSum
    rw [hn 0, hn 1, hn 2]
    ring
  have hsumP : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (cyclicReference p tau 0)
      (cyclicReference p tau 1) (cyclicReference p tau 2) =
      3 * cyclicReferencePairLength p tau := by
    rw [pair_size_eq_sum, Fin.sum_univ_three, hP 0, hP 1, hP 2]
    ring
  rw [hsumP, hsumN, hT]
  unfold cyclicReferenceInputLength cyclicReferencePairLength
  have hscale : cyclicReferenceScale p tau * (3 : ℝ) ^ (1 / p) * (2 - tau) = 1 := by
    unfold cyclicReferenceScale
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (1 / p)).ne',
      (show 2 - tau ≠ 0 by linarith [ht.2])]
  have he : 3 * cyclicReferenceScale p tau * cyclicCostPerInput p ell tau =
      (2 - ell) * (3 * (_root_.HlawkaSchatten.DiagonalConstruction.cyclicA p tau * cyclicReferenceScale p tau)) +
        ell * (cyclicReferenceScale p tau * (3 : ℝ) ^ (1 / p) * (2 - tau)) -
        3 * (_root_.HlawkaSchatten.DiagonalConstruction.cyclicB p tau * cyclicReferenceScale p tau) := by
    unfold cyclicCostPerInput
    ring
  rw [hcost, hscale] at he
  linarith only [he]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

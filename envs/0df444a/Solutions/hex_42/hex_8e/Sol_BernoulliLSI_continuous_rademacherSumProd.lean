-- Prove2me | solution 1 for BernoulliLSI.continuous_rademacherSumProd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:16:16.458739+00:00
-- url     : https://prove2.me/submissions/e4aab7d0-56df-4aa4-9a42-ac3c57ba3275

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
open EfronSteinApp GaussianPoincare
namespace BernoulliLSI
theorem _root_.solution (n : ℕ) : Continuous (rademacherSumProd n) := by
  unfold rademacherSumProd
  have hsum : Continuous (fun x : RademacherSpace n => ∑ i : Fin n, x i) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_apply i
  exact hsum.const_smul ((√n)⁻¹)
end BernoulliLSI

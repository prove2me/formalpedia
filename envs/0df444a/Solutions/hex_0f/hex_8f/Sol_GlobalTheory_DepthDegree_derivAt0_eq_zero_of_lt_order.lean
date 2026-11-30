-- Prove2me | solution 1 for GlobalTheory.DepthDegree.derivAt0_eq_zero_of_lt_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:34:16.297641+00:00
-- url     : https://prove2.me/submissions/a5571269-beff-4a9a-a2b1-a6720e111f7a

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartIndependentClosedField
import Definitions.hex_b4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDifferentialOperatorDepthEqIInfMonomi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DepthDegree
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth GlobalTheory.LawLog GlobalTheory.FactorDepth GlobalTheory.DepthField
variable {C : Type} [Field C]
namespace GlobalTheory.DepthDegree
theorem _root_.solution {σ : Type} (P : MvPolynomial σ C) (g : MvPowerSeries σ C)
    (h : (P.totalDegree : ℕ∞) < g.order) : derivAt0 P g = 0 := by
  refine Finset.sum_eq_zero fun α hα => ?_
  have h1 : (((Finsupp.degree α : ℕ)) : ℕ∞) < g.order := by
    refine lt_of_le_of_lt ?_ h
    exact_mod_cast (MvPolynomial.le_totalDegree hα)
  rw [coeff_of_lt_order h1, mul_zero]
end GlobalTheory.DepthDegree

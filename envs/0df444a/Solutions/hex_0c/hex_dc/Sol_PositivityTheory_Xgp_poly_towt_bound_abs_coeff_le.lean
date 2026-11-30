-- Prove2me | solution 1 for PositivityTheory.Xgp.poly_towt_bound.abs_coeff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:14:53.17636+00:00
-- url     : https://prove2.me/submissions/e0768cf9-ad7c-4c32-853c-e1dd18d1b649

import Mathlib
import Definitions.hex_67.hex_1a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PairRelationOfScaledRatio
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_1a.hex_01.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPolyTowtBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.poly_towt_bound
namespace PositivityTheory.Xgp.poly_towt_bound
theorem _root_.solution {σ : Type} (P : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :
    |coeff m P| ≤ ∑ d ∈ P.support, |coeff d P| := by
  by_cases h : m ∈ P.support
  · exact Finset.single_le_sum (f := fun d => |coeff d P|) (fun _ _ => abs_nonneg _) h
  · rw [notMem_support_iff.mp h, abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
end PositivityTheory.Xgp.poly_towt_bound

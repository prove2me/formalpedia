-- Prove2me | solution 1 for GlobalTheory.T.mobius_change_of_variables_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:42:58.671282+00:00
-- url     : https://prove2.me/submissions/b9b964d4-4e97-4f0f-8431-65def2a5bf82

import Mathlib
import Definitions.hex_ac.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MobiusChangeOfVariablesPair
import Definitions.hex_21.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContDiffAtFrameEntry
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_f0.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MobiusChangeOfVariablesPairStatement
import Theorems.hex_73.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_integral_mob_sq_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : Matrix (Fin 2) (Fin 2) ℂ), IsUnit g.det → ∀ f : ℂ × ℂ → ℝ, ∫ p : ℂ × ℂ, (Complex.normSq (GlobalTheory.CompanionTheory.Ar.PB.FibPt.mobD g p.1) * Complex.normSq (GlobalTheory.CompanionTheory.Ar.PB.FibPt.mobD g p.2)) * f (GlobalTheory.CompanionTheory.Ar.PB.FibPt.mob g p.1, GlobalTheory.CompanionTheory.Ar.PB.FibPt.mob g p.2) = ∫ q : ℂ × ℂ, f q := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.FibPt.integral_mob_sq_main | exact GlobalTheory.CompanionTheory.Ar.PB.FibPt.integral_mob_sq_main | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.FibPt.integral_mob_sq_main <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.FlatSmooth.comp_eq_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:44:46.820717+00:00
-- url     : https://prove2.me/submissions/2f654c2b-50b9-4cbd-8d71-bf3532333b7e

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatSmooth
namespace GlobalTheory.FlatSmooth
theorem _root_.solution (g : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] Fl g) :
    (symp g).compContinuousLinearMap L = (1 / 2 : ℝ) • quadL g F L L := by
  ext v
  simp [quadL, Fin.sum_univ_two, symp_apply, riem, Function.update_apply]
  ring
end GlobalTheory.FlatSmooth

-- Prove2me | solution 1 for CrystallineSemistableComparison.PostcompositionHomotopy.post_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:13:40.043801+00:00
-- url     : https://prove2.me/submissions/62310315-6c3a-4fc0-b4d3-2daf2e9c712a

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
import Theorems.hex_9f.hex_19.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_post_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison CrystallineSemistableComparison.PostcompositionHomotopy
open GlobalTheory.EtC
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.PostcompositionHomotopy
theorem _root_.solution (K : Cx R) {F G : Shv R} (n : ℤ) (x : HK R K F n) : HK.post R K (0 : F ⟶ G) n x = 0 := by
  have h := post_add K (0 : F ⟶ G) 0 n x
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
end CrystallineSemistableComparison.PostcompositionHomotopy

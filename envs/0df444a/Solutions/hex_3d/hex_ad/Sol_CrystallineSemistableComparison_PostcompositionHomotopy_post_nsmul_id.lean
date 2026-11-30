-- Prove2me | solution 1 for CrystallineSemistableComparison.PostcompositionHomotopy.post_nsmul_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:13:50.81313+00:00
-- url     : https://prove2.me/submissions/d726d574-38c2-4e82-9fa8-453e0ef8b8ce

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
import Theorems.hex_73.hex_da.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_post_id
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
theorem _root_.solution (K : Cx R) (F : Shv R) (n : ℤ) (k : ℕ) (x : HK R K F n) : HK.post R K (k • 𝟙 F) n x = k • x := by
  induction k with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    have h := post_add K (0 : F ⟶ F) 0 n x
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  | succ k ih => rw [succ_nsmul, succ_nsmul, post_add, ih, post_id]
end CrystallineSemistableComparison.PostcompositionHomotopy

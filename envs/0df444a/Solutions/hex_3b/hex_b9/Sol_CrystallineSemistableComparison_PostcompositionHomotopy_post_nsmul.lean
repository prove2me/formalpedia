-- Prove2me | solution 1 for CrystallineSemistableComparison.PostcompositionHomotopy.post_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:15:13.100668+00:00
-- url     : https://prove2.me/submissions/151998d3-5308-4b51-9c5e-aa07f4a9a8e4

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
import Theorems.hex_9f.hex_19.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_post_add
import Theorems.hex_20.hex_6d.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_post_zero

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
theorem _root_.solution (K : Cx R) {F G : Shv R} (f : F ⟶ G) (n : ℤ) (k : ℕ) (x : HK R K F n) :
    HK.post R K (k • f) n x = k • HK.post R K f n x := by
  induction k with
  | zero => rw [zero_nsmul, zero_nsmul, post_zero]
  | succ k ih => rw [succ_nsmul, succ_nsmul, post_add, ih]
end CrystallineSemistableComparison.PostcompositionHomotopy

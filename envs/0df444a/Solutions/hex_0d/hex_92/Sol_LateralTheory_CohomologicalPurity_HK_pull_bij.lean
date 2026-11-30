-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.HK.pull_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:40:18.282182+00:00
-- url     : https://prove2.me/submissions/4a60a3c5-8897-41c4-a529-627c5a3fbd34

import Definitions.hex_fc.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPf
import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
import Theorems.hex_21.hex_77.Thm_P2M_LateralTheory_CohomologicalPurity_HK_pull_comp__dfd65af9b879
import Theorems.hex_89.hex_ee.Thm_P2M_LateralTheory_CohomologicalPurity_HK_pull_id__402aab1a4df7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
namespace HK
theorem _root_.solution (R : Type) [CommRing R] {K L : Cx R} (f : K ⟶ L) [IsIso f] (F : Shv R) (n : ℤ) :
    Function.Bijective (HK.pull R f F n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨HK.pull R (inv f) F n, fun x => ?_, fun x => ?_⟩
  · rw [← HK.pull_comp', IsIso.inv_hom_id, HK.pull_id']
  · rw [← HK.pull_comp', IsIso.hom_inv_id, HK.pull_id']
end HK
end LateralTheory.CohomologicalPurity

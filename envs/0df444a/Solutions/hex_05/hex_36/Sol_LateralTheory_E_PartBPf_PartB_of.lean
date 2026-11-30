-- Prove2me | solution 1 for LateralTheory.E.PartBPf.PartB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:05:31.365927+00:00
-- url     : https://prove2.me/submissions/1e152fa5-f8ba-41a4-b8a2-984fbbb6dbfa

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_a2.hex_35.Def_Development_EtaleCohomology_EtaleSheaves_PartBPf
import Theorems.hex_92.hex_8a.Thm_LateralTheory_E_PartBPf_comp_mem
import Theorems.hex_e9.hex_d1.Thm_LateralTheory_E_PartBPf_comp_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.PartDiagCut
open LateralTheory LateralTheory.E LateralTheory.E.PartBPf
namespace LateralTheory.E.PartBPf
theorem _root_.solution : LateralTheory.E.PartDiagCut.PartB := by
  intro B _ I P x hx
  rw [Pi.isUnit_iff]
  intro e
  exact comp_unit I e.1 (x e) (comp_mem I P x hx e)
end LateralTheory.E.PartBPf

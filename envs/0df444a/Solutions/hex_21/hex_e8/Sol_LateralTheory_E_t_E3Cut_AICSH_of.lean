-- Prove2me | solution 1 for LateralTheory.E.t_E3Cut.AICSH_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:02:33.309225+00:00
-- url     : https://prove2.me/submissions/ecdf4fb8-24e1-463c-b7db-51e934fd7c6c

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_6f.hex_f9.Def_Development_EtaleCohomology_EtaleSheaves_AICSHPf
import Theorems.hex_bc.hex_95.Thm_LateralTheory_E_AICSHPf_henselian
import Theorems.hex_8e.hex_90.Thm_LateralTheory_E_AICSHPf_algClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E3Cut
namespace LateralTheory.E.t_E3Cut
theorem _root_.solution : AICSH := by
  intro T _ _ _ hA
  let _ := LateralTheory.E.AICSHPf.henselian hA
  have := LateralTheory.E.AICSHPf.algClosed hA
  exact ⟨inferInstance, inferInstance⟩
end LateralTheory.E.t_E3Cut

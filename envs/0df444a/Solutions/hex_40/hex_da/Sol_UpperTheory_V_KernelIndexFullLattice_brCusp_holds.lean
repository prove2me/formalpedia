-- Prove2me | solution 1 for UpperTheory.V.KernelIndexFullLattice.brCusp_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:37:16.989163+00:00
-- url     : https://prove2.me/submissions/efc23e30-d5a0-42c3-96d6-b0c7a57d1dd7

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_02.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_BrCusp
import Theorems.hex_48.hex_e7.Thm_UpperTheory_V_Cm_isCuspForm_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.KernelIndexFullLattice
theorem _root_.solution :
    UpperTheory.V.KernelIndexFullLattice.BrCusp :=
  fun _ _ _ _ _ φ h => (UpperTheory.V.Cm.isCuspForm_iff φ).1 h
end UpperTheory.V.KernelIndexFullLattice

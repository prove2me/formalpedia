-- Prove2me | solution 1 for LateralTheory.E.LeafTwistIsoPf.leafTwSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:09:20.729582+00:00
-- url     : https://prove2.me/submissions/7ee9c010-b698-4dca-b076-750c93795591

import Definitions.hex_59.hex_33.Def_Development_EtaleCohomology_EtaleSheaves_LeafKillCut
import Definitions.hex_76.hex_63.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwInjPf
import Definitions.hex_f7.hex_71.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSurjPf
import Definitions.hex_f7.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_PullMonoPf
import Definitions.hex_09.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfC
import Definitions.hex_06.hex_ba.Def_Development_EtaleCohomology_EtaleSheaves_ClassSecPf
import Definitions.hex_1b.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistIsoPf
import Theorems.hex_65.hex_ae.Thm_LateralTheory_E_LeafTwInjPf_LeafTwInj_of
import Theorems.hex_89.hex_ae.Thm_LateralTheory_E_LeafTwSecPf_LeafTwSurj_of
import Theorems.hex_88.hex_3a.Thm_P2M_LateralTheory_E_LeafTwSecPf_LeafTwSec_of__1cae1a3fc603


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwistIsoPf
namespace LateralTheory.E.LeafTwistIsoPf
theorem _root_.solution : LateralTheory.E.LeafTwistPf.LeafTwSec :=
  LateralTheory.E.LeafTwSecPf.LeafTwSec_of' LateralTheory.E.LeafTwInjPf.LeafTwInj_of LateralTheory.E.LeafTwSecPf.LeafTwSurj_of
end LateralTheory.E.LeafTwistIsoPf

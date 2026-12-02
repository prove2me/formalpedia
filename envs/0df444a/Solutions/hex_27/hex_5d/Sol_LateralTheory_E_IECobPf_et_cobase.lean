-- Prove2me | solution 1 for LateralTheory.E.IECobPf.et_cobase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:49:18.395985+00:00
-- url     : https://prove2.me/submissions/166bf9fc-0eef-47bb-93f8-d630d0448d48

import Definitions.hex_b6.hex_3a.Def_Development_EtaleCohomology_EtaleSheaves_StrictLocalStalks
import Definitions.hex_42.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_IECobPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.IECobPf
namespace LateralTheory.E.IECobPf
theorem _root_.solution : Et.IsStableUnderCobaseChange :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff).2 RingHom.Etale.isStableUnderBaseChange
end LateralTheory.E.IECobPf

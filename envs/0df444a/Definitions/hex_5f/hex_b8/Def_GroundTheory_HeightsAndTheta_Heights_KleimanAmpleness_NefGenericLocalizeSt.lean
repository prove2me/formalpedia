-- Prove2me | Definitions.hex_5f.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_NefGenericLocalizeSt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_NefGenericLocalizeSt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-25T06:26:08.066854+00:00
-- url     : https://prove2.me/theorems/5fb8479f-e4fd-5ca4-9427-0cd164aad0c6
-- title:
--   Nef Generic Localize St
-- statement:
--   Definitions and structural lemmas for Nef Generic Localize St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/NefGenericLocalizeSt.lean

import Mathlib
import Definitions.hex_61.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_NefGenericDVRSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
def NefGenericLocalize.Statement : Prop :=
  NefGenericDVR.Statement → Kleiman.NefGeneric.Statement.{0, 0}
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization



-- Prove2me | Definitions.hex_00.hex_c4.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_Bridge
-- name    : Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_Bridge
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:48:44.00885+00:00
-- url     : https://prove2.me/theorems/00c47929-0891-53dc-96c0-6614c10538c0
-- title:
--   Bridge
-- statement:
--   Definitions and structural lemmas for Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CoprimeLiftBounds/CoprimeLiftProofs/Bridge.lean

import Definitions.hex_fe.hex_72.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_StatBridgeChiOne
import Definitions.hex_3a.hex_61.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_KeyMul
import Definitions.hex_3d.hex_cd.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_LiftBound
import Definitions.hex_8f.hex_c9.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_YGenCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG
end Formalism.RepresentationBoundsCohomology.BR



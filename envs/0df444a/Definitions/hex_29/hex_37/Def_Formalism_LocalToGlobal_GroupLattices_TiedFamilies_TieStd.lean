-- Prove2me | Definitions.hex_29.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieStd
-- name    : Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieStd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T18:55:42.85675+00:00
-- url     : https://prove2.me/theorems/29370023-9580-5ca7-b9d0-023a44add111
-- title:
--   Tie Std
-- statement:
--   Definitions and structural lemmas for Tie Std, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TieStd.lean

import Definitions.hex_bf.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_TiedRec
import Definitions.hex_bb.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField Matrix
namespace Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.G



-- Prove2me | Definitions.hex_3d.hex_86.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_LocLift
-- name    : Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_LocLift
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T20:33:50.35289+00:00
-- url     : https://prove2.me/theorems/3d865f5c-078f-47a9-9ba1-5d8ea3b0782c
-- title:
--   Loc Lift
-- statement:
--   Definitions and structural lemmas for Loc Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitLocalLifts/SplitLocalLiftProofs/LocLift.lean

import Definitions.hex_5e.hex_64.Def_Formalism_WachLatticeTwists_SplitLocalLifts_Cocycles1MapOfEquivariant
import Definitions.hex_37.hex_05.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SelmerInjColumnPlace
import Definitions.hex_93.hex_cc.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_RowCol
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
namespace Formalism.RepresentationBoundsCohomology.JL
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR
end Formalism.RepresentationBoundsCohomology.JL



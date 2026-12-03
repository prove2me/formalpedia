-- Prove2me | Definitions.hex_04.hex_14.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatMuOfRowTest
-- name    : Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatMuOfRowTest
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T08:12:27.398067+00:00
-- url     : https://prove2.me/theorems/0414c431-117c-54bc-aa6c-d62926f9bbec
-- title:
--   Rat Mu Of Row Test
-- statement:
--   Definitions and structural lemmas for Rat Mu Of Row Test, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RationalAdjoints/RatMuOfRowTest.lean

import Mathlib
import Definitions.hex_5c.hex_e1.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatZOfTests
import Definitions.hex_55.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_CoordRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
open scoped InnerProductSpace
noncomputable section
namespace Formalism.IndefR.Rat
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Cx.CxData
end Formalism.IndefR.Rat



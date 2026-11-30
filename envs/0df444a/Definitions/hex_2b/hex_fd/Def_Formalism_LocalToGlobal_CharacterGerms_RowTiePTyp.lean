-- Prove2me | Definitions.hex_2b.hex_fd.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePTyp
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTiePTyp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T22:46:05.314642+00:00
-- url     : https://prove2.me/theorems/2bfdec1c-afb8-526e-ae02-2d118b88912e
-- title:
--   Row Tie PTyp
-- statement:
--   Definitions and structural lemmas for Row Tie PTyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePTyp.lean

import Definitions.hex_e4.hex_44.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace TypAr
variable {C : Type} [Field C] {V : VF C}
end TypAr
end Formalism.L2.FormalSeriesBounds



-- Prove2me | Definitions.hex_03.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientSemisimpleRestriction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientSemisimpleRestriction
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:46:58.760234+00:00
-- url     : https://prove2.me/theorems/03096676-80be-48a3-8a2a-dc286b075534
-- title:
--   Subquotient Semisimple Restriction
-- statement:
--   Definitions and structural lemmas for Subquotient Semisimple Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubquotientSemisimpleRestriction.lean

import Mathlib
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
namespace GlobalTheory.IrrSubImage
variable {k H V Y Q : Type} [Field k] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup Y]
  [Module k Y] [AddCommGroup Q] [Module k Q]
section Quot
variable {G X : Type} [Group G] [AddCommGroup X] [Module k X]
end Quot
end GlobalTheory.IrrSubImage



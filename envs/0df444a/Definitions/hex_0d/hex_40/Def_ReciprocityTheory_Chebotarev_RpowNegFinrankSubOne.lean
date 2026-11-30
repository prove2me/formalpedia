-- Prove2me | Definitions.hex_0d.hex_40.Def_ReciprocityTheory_Chebotarev_RpowNegFinrankSubOne
-- name    : ReciprocityTheory_Chebotarev_RpowNegFinrankSubOne
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:47:02.708891+00:00
-- url     : https://prove2.me/theorems/0d402acd-e434-45c8-9bdd-4fc3706c2297
-- title:
--   Rpow Neg Finrank Sub One
-- statement:
--   Definitions and structural lemmas for Rpow Neg Finrank Sub One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/RpowNegFinrankSubOne.lean

import Definitions.hex_f4.hex_4d.Def_ReciprocityTheory_Chebotarev_AbsLogSubLogLeOfHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.Units
open scoped Classical
namespace ReciprocityTheory.Cheb
variable {E : Type} [Field E] [NumberField E]
end ReciprocityTheory.Cheb



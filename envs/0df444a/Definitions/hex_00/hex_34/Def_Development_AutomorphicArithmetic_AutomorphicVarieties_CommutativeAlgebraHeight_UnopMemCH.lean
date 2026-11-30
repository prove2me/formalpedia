-- Prove2me | Definitions.hex_00.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UnopMemCH
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UnopMemCH
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:05:45.374799+00:00
-- url     : https://prove2.me/theorems/00341b8d-62ee-4cbb-af38-fd7ea4077af0
-- title:
--   Unop Mem CH
-- statement:
--   Definitions and structural lemmas for Unop Mem CH, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/UnopMemCH.lean

import Definitions.hex_e1.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_OfDetToDet
import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
section SlopeTestRemainingChoices
variable {n : ℕ} {A E : Type} [CommRing A] [Ring E] [Algebra A E]
end SlopeTestRemainingChoices



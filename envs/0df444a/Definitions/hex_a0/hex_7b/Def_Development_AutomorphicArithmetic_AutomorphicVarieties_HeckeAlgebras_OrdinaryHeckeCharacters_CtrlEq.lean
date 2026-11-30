-- Prove2me | Definitions.hex_a0.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_CtrlEq
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_CtrlEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:11:21.639404+00:00
-- url     : https://prove2.me/theorems/a07b8b88-0eaf-45bc-ae9c-6883f0eb4bd5
-- title:
--   Ctrl Eq
-- statement:
--   Definitions and structural lemmas for Ctrl Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/CtrlEq.lean

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi



-- Prove2me | Definitions.hex_ba.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FinChar
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FinChar
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:45:46.263643+00:00
-- url     : https://prove2.me/theorems/ba6a7f94-5eea-5df8-8b7d-fa48135a5880
-- title:
--   Fin Char
-- statement:
--   Definitions and structural lemmas for Fin Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FinChar.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
namespace UpperTheory.V.Lib.FinChar
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
end UpperTheory.V.Lib.FinChar



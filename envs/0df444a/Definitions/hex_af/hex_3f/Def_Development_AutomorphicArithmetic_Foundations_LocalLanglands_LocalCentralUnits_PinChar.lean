-- Prove2me | Definitions.hex_af.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinChar
-- name    : Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinChar
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:07:43.467159+00:00
-- url     : https://prove2.me/theorems/af3fa9cd-a690-4b9b-94e9-7ede82f45477
-- title:
--   Pin Char
-- statement:
--   Definitions and structural lemmas for Pin Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinChar.lean

import Mathlib
import Definitions.hex_db.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SumChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ComplexConjugate
namespace UpperTheory.Zero.LLC.CharacterSumPairs
variable {G : Type} [CommGroup G] [Fintype G]
noncomputable def dif (A B : Finset (G →* ℂˣ)) (z : G) : ℂ :=
  ∑ χ ∈ A, ((χ z : ℂˣ) : ℂ) - ∑ χ ∈ B, ((χ z : ℂˣ) : ℂ)
end UpperTheory.Zero.LLC.CharacterSumPairs



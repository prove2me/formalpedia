-- Prove2me | Definitions.hex_96.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ExistsDeterminantPairMapOfAlgHom
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ExistsDeterminantPairMapOfAlgHom
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:24:51.705371+00:00
-- url     : https://prove2.me/theorems/9658e807-2882-4d98-ba3c-8d3bf9750a44
-- title:
--   Exists Determinant Pair Map Of Alg Hom
-- statement:
--   Definitions and structural lemmas for Exists Determinant Pair Map Of Alg Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeilGroupCharacters/ExistsDeterminantPairMapOfAlgHom.lean

import Definitions.hex_34.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_Inertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
section SlopeTestRemainingChoices
open Polynomial
variable {n : ℕ} {A A' A'' G : Type} [CommRing A] [CommRing A'] [CommRing A''] [Group G]
end SlopeTestRemainingChoices



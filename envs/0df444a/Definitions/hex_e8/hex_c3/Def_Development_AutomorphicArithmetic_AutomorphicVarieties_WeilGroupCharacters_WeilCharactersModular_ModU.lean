-- Prove2me | Definitions.hex_e8.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_WeilCharactersModular_ModU
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_WeilCharactersModular_ModU
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:28:48.503702+00:00
-- url     : https://prove2.me/theorems/e8c39766-5833-5971-8568-b1a2cd2aeff8
-- title:
--   Mod U
-- statement:
--   Definitions and structural lemmas for Mod U, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeilGroupCharacters/WeilCharactersModular/ModU.lean

import Definitions.hex_a7.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LocCFTAll
import Definitions.hex_05.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_WeilCharactersModular_ToZModOneIff
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.W



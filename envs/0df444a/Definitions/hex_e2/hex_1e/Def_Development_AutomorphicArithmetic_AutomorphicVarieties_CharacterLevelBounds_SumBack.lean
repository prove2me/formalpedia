-- Prove2me | Definitions.hex_e2.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_SumBack
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_SumBack
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:16:57.798715+00:00
-- url     : https://prove2.me/theorems/e21ec64b-a16f-5648-bc8a-6c4865366fac
-- title:
--   Sum Back
-- statement:
--   Definitions and structural lemmas for Sum Back, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CharacterLevelBounds/SumBack.lean

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr



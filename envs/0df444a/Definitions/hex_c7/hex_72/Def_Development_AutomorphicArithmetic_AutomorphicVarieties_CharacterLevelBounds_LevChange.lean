-- Prove2me | Definitions.hex_c7.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LevChange
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LevChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:09:45.081297+00:00
-- url     : https://prove2.me/theorems/c7722252-e9c0-4322-b204-fe6256825648
-- title:
--   Lev Change
-- statement:
--   Definitions and structural lemmas for Lev Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CharacterLevelBounds/LevChange.lean

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr



-- Prove2me | Definitions.hex_1b.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GaloisRepPropertiesInvariantUnderConjugation
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GaloisRepPropertiesInvariantUnderConjugation
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T14:40:11.951143+00:00
-- url     : https://prove2.me/theorems/1bf307c0-03fd-5936-bcb9-b121f416c6d9
-- title:
--   Galois Rep Properties Invariant Under Conjugation
-- statement:
--   Definitions and structural lemmas for Galois Rep Properties Invariant Under Conjugation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/GaloisRepPropertiesInvariantUnderConjugation.lean

import Definitions.hex_2f.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_QuadSplit
import Definitions.hex_08.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LevelIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Sd.S2



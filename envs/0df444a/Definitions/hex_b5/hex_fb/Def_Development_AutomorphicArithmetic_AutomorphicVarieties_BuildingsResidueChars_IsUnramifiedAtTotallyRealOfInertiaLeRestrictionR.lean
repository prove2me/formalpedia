-- Prove2me | Definitions.hex_b5.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsUnramifiedAtTotallyRealOfInertiaLeRestrictionR
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsUnramifiedAtTotallyRealOfInertiaLeRestrictionR
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T10:41:52.842256+00:00
-- url     : https://prove2.me/theorems/b5fbe8b6-d2c3-5d65-9ea4-3df2011dc8bd
-- title:
--   Is Unramified At Totally Real Of Inertia Le Restriction R
-- statement:
--   Definitions and structural lemmas for Is Unramified At Totally Real Of Inertia Le Restriction R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IsUnramifiedAtTotallyRealOfInertiaLeRestrictionR.lean

import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_3e.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_IneAbs
import Definitions.hex_ef.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_IneCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.UnitaryBC UpperTheory.V
open UpperTheory.V.W (Plc Lp resP)



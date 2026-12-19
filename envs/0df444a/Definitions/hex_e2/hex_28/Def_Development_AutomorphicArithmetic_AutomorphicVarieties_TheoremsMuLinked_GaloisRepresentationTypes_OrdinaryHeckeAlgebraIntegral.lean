-- Prove2me | Definitions.hex_e2.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_OrdinaryHeckeAlgebraIntegral
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_OrdinaryHeckeAlgebraIntegral
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T16:51:02.238325+00:00
-- url     : https://prove2.me/theorems/e2287407-4f5e-5a6a-82f6-4e00ddcd9c41
-- title:
--   Ordinary Hecke Algebra Integral
-- statement:
--   Definitions and structural lemmas for Ordinary Hecke Algebra Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/GaloisRepresentationTypes/OrdinaryHeckeAlgebraIntegral.lean

import Definitions.hex_25.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_ResidualRepOne
import Definitions.hex_60.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_PresCnts
import Definitions.hex_1f.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_DOSmall
import Definitions.hex_39.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_ArPres
import Definitions.hex_f1.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_UnrLoc
import Definitions.hex_b7.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AutomorphicDetection_ArPl
import Definitions.hex_55.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_PsiInj
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.HV UpperTheory.V.Th GlobalTheory.GalOfCusp



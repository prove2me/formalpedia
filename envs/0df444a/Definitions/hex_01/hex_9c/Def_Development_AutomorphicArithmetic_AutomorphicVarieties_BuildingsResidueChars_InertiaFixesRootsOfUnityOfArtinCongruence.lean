-- Prove2me | Definitions.hex_01.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InertiaFixesRootsOfUnityOfArtinCongruence
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InertiaFixesRootsOfUnityOfArtinCongruence
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T20:20:42.063773+00:00
-- url     : https://prove2.me/theorems/019cbc1a-e128-56b7-8d98-47e106242f78
-- title:
--   Inertia Fixes Roots Of Unity Of Artin Congruence
-- statement:
--   Definitions and structural lemmas for Inertia Fixes Roots Of Unity Of Artin Congruence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/InertiaFixesRootsOfUnityOfArtinCongruence.lean

import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_9b.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ConclusionAbsPow_62651d105448ad37
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_df.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CyclotomicCharEqLocPowOfLocalArtinUnit
import Definitions.hex_92.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_NormLocPowSubOneLeOfValuationSubOneLe
import Definitions.hex_e9.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FixesRootsOfUnityOfCyclotomicCharNearOne
import Definitions.hex_e1.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InertiaFixesRootsOfUnityPrimeToResidueChar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N ValuativeRel
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField



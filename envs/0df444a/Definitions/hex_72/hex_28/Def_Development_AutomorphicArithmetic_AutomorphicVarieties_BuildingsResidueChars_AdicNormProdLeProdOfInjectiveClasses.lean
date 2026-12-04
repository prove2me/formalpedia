-- Prove2me | Definitions.hex_72.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdicNormProdLeProdOfInjectiveClasses
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdicNormProdLeProdOfInjectiveClasses
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:34:12.611578+00:00
-- url     : https://prove2.me/theorems/722895a4-c753-5945-a934-9299108ff7ea
-- title:
--   Adic Norm Prod Le Prod Of Injective Classes
-- statement:
--   Definitions and structural lemmas for Adic Norm Prod Le Prod Of Injective Classes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/AdicNormProdLeProdOfInjectiveClasses.lean

import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CongruenceNumberRankThree
import Definitions.hex_74.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingPadicAlgClPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp UpperTheory.V.Af



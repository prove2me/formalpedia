-- Prove2me | Definitions.hex_12.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_FactsOfPre
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_FactsOfPre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:36:18.721198+00:00
-- url     : https://prove2.me/theorems/12effa8d-1887-5cab-895d-bebe9cde599b
-- title:
--   Facts Of Pre
-- statement:
--   Definitions and structural lemmas for Facts Of Pre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/FactsOfPre.lean

import Definitions.hex_ab.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_Tie0CutOfTie0
import Definitions.hex_ab.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_CompatibilityTiesEigenRestriction
import Definitions.hex_26.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ExistsUnitOneAddGenerator
import Definitions.hex_3a.hex_b1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AdmissibleJOfRestricted
import Definitions.hex_3f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrvG6OfAdmissibleStatement
import Definitions.hex_96.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidualRankPartExistsOfJointConditionStatement
import Definitions.hex_c2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralElementsFromIdempotentCoeffsStatement
import Definitions.hex_17.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceMemAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.GalC
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory Tr
variable {D : D7}
set_option maxHeartbeats 1000000 in

@[reducible] def nchCut (c : CutD D) (x : NChoice D) : NChoice (cut D c) := { x with }
end UpperTheory.GalC



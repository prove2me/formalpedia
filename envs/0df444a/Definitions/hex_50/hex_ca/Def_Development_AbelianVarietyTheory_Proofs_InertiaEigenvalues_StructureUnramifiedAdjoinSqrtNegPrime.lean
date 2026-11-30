-- Prove2me | Definitions.hex_50.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StructureUnramifiedAdjoinSqrtNegPrime
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StructureUnramifiedAdjoinSqrtNegPrime
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:56:30.294948+00:00
-- url     : https://prove2.me/theorems/50ca45dd-205f-59f2-afaf-47abe246269c
-- title:
--   Structure Unramified Adjoin Sqrt Neg Prime
-- statement:
--   Definitions and structural lemmas for Structure Unramified Adjoin Sqrt Neg Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StructureUnramifiedAdjoinSqrtNegPrime.lean

import Mathlib
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_55.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankKsEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
namespace GlobalTheory.SqrtNegL
open Polynomial
end GlobalTheory.SqrtNegL



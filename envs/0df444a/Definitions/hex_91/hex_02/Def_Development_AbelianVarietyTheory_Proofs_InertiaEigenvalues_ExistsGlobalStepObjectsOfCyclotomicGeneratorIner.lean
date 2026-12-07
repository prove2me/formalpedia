-- Prove2me | Definitions.hex_91.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGlobalStepObjectsOfCyclotomicGeneratorIner
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGlobalStepObjectsOfCyclotomicGeneratorIner
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:29:27.879175+00:00
-- url     : https://prove2.me/theorems/9102b49d-2bc9-53be-ad3a-8c5930d7b588
-- title:
--   Exists Global Step Objects Of Cyclotomic Generator Iner
-- statement:
--   Definitions and structural lemmas for Exists Global Step Objects Of Cyclotomic Generator Iner, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGlobalStepObjectsOfCyclotomicGeneratorIner.lean

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_b3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterValuesInjectiveLength
import Definitions.hex_3b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInertiaCyclotomicGeneratesUnitsModStatement
import Definitions.hex_66.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitSubCharValuesOfCyclotomicGeneratorStatement
import Definitions.hex_4a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HenselRootsOfLocalFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut
noncomputable section
namespace GlobalTheory.UseFive
open GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.ConsExists GlobalTheory.SpanRing
section Record
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc)
end Record
end GlobalTheory.UseFive
end



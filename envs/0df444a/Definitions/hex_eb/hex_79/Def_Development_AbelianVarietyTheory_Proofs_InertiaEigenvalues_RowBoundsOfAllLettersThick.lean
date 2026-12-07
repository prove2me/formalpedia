-- Prove2me | Definitions.hex_eb.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowBoundsOfAllLettersThick
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowBoundsOfAllLettersThick
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:42:57.604477+00:00
-- url     : https://prove2.me/theorems/eb794669-b61b-50d4-a2fb-25468748474a
-- title:
--   Row Bounds Of All Letters Thick
-- statement:
--   Definitions and structural lemmas for Row Bounds Of All Letters Thick, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RowBoundsOfAllLettersThick.lean

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_d2.hex_0c.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_InertPlacesGoodSet
import Theorems.hex_02.hex_aa.Thm_Formalism_MainNotions_N_nLet_neZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
namespace GlobalTheory.RowsThick
attribute [local instance] nLet_neZero
section Facts
variable {D : D7} (L : SizeData₂ D)
end Facts
end GlobalTheory.RowsThick



-- Prove2me | Definitions.hex_c3.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoCharacterOffsetUnramified
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoCharacterOffsetUnramified
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:19:33.17982+00:00
-- url     : https://prove2.me/theorems/c3171e1c-4d07-5797-8c1d-605494bdd046
-- title:
--   No Character Offset Unramified
-- statement:
--   Definitions and structural lemmas for No Character Offset Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NoCharacterOffsetUnramified.lean

import Mathlib
import Definitions.hex_a4.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cut
namespace GlobalTheory.UnrNoChi
variable {D : D7} (i : D.nd.Loc)
end GlobalTheory.UnrNoChi



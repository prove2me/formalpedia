-- Prove2me | Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeZeroSectionClassProperties
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeZeroSectionClassProperties
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T22:37:39.211099+00:00
-- url     : https://prove2.me/theorems/df399657-0c06-5d0a-816f-967993544cbc
-- title:
--   Degree Zero Section Class Properties
-- statement:
--   Definitions and structural lemmas for Degree Zero Section Class Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeZeroSectionClassProperties.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSecStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace GlobalTheory.EtC.SectionClass
variable (R : Type) [CommRing R] (F : Shv R) (X : Scheme.{0})
end GlobalTheory.EtC.SectionClass



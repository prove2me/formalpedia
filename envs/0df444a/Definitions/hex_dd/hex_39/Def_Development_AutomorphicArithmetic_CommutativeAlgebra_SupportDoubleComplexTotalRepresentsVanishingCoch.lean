-- Prove2me | Definitions.hex_dd.hex_39.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SupportDoubleComplexTotalRepresentsVanishingCoch
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_SupportDoubleComplexTotalRepresentsVanishingCoch
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:40:16.095424+00:00
-- url     : https://prove2.me/theorems/dd39aa3c-04f0-5559-93f5-381fecc0f31b
-- title:
--   Support Double Complex Total Represents Vanishing Coch
-- statement:
--   Definitions and structural lemmas for Support Double Complex Total Represents Vanishing Coch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SupportDoubleComplexTotalRepresentsVanishingCoch.lean

import Mathlib
import Definitions.hex_5b.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceRes
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut UpperTheory.Et.Prd



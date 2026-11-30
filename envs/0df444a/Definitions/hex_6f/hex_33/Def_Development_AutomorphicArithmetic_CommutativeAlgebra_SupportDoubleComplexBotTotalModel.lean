-- Prove2me | Definitions.hex_6f.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SupportDoubleComplexBotTotalModel
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_SupportDoubleComplexBotTotalModel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:45:41.679843+00:00
-- url     : https://prove2.me/theorems/6f33d7a6-2d80-5b97-95df-305c2864c933
-- title:
--   Support Double Complex Bot Total Model
-- statement:
--   Definitions and structural lemmas for Support Double Complex Bot Total Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SupportDoubleComplexBotTotalModel.lean

import Mathlib
import Definitions.hex_5b.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceRes
import Definitions.hex_dd.hex_39.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SupportDoubleComplexTotalRepresentsVanishingCoch
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut UpperTheory.Et.Prd
namespace UpperTheory.ConstantCochains
variable {R : Type} [CommRing R] {E : Spc} {K : Cx R}
def cst {U : Scheme.{0}} {a b : ℤ} (e : a = b) (v : Sec (K.X a) U) : Sec (K.X b) U := e ▸ v
end UpperTheory.ConstantCochains



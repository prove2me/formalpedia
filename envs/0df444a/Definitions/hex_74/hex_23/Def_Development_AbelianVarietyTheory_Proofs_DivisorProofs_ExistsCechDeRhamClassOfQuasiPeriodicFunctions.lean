-- Prove2me | Definitions.hex_74.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechDeRhamClassOfQuasiPeriodicFunctions
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechDeRhamClassOfQuasiPeriodicFunctions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:58:56.614303+00:00
-- url     : https://prove2.me/theorems/742365d9-3e74-5ade-bd1a-7a622ff9a1df
-- title:
--   Exists Cech De Rham Class Of Quasi Periodic Functions
-- statement:
--   Definitions and structural lemmas for Exists Cech De Rham Class Of Quasi Periodic Functions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCechDeRhamClassOfQuasiPeriodicFunctions.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_d5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRules
import Definitions.hex_bd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationRulesStatement
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationRestrictionEqStatement
import Definitions.hex_4f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedAlgebraicFormFderivUniformisedStatement
import Definitions.hex_ec.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerOneFormEqZeroOfUniformisedValuesStatement
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfValEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.CechPer
end GlobalTheory.CechPer



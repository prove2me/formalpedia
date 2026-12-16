-- Prove2me | Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeRhamClassEqZeroOfPeriodsZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeRhamClassEqZeroOfPeriodsZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:48:34.334069+00:00
-- url     : https://prove2.me/theorems/a8a910a4-8b4c-5633-a8c2-ce604678bf84
-- title:
--   Cech De Rham Class Eq Zero Of Periods Zero
-- statement:
--   Definitions and structural lemmas for Cech De Rham Class Eq Zero Of Periods Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechDeRhamClassEqZeroOfPeriodsZero.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_d5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRules
import Definitions.hex_bd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationRulesStatement
import Definitions.hex_ec.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerOneFormEqZeroOfUniformisedValuesStatement
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegOfPeriodicOfIsRegSubStatement
import Definitions.hex_d4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularOnOpenUniformisedOfLocallyStatement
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
open Opposite GlobalTheory.CatCoh
namespace GlobalTheory.CechPer
end GlobalTheory.CechPer



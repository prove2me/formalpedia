-- Prove2me | Definitions.hex_14.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicPrimitiveOfCechDeRhamPeriods
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicPrimitiveOfCechDeRhamPeriods
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:19:55.091299+00:00
-- url     : https://prove2.me/theorems/145bfc8e-fc43-57bb-a9dc-c5567f19a9ff
-- title:
--   Exists Holomorphic Primitive Of Cech De Rham Periods
-- statement:
--   Definitions and structural lemmas for Exists Holomorphic Primitive Of Cech De Rham Periods, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHolomorphicPrimitiveOfCechDeRhamPeriods.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_d5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRules
import Definitions.hex_bd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationRulesStatement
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
namespace GlobalTheory.CechPer
end GlobalTheory.CechPer



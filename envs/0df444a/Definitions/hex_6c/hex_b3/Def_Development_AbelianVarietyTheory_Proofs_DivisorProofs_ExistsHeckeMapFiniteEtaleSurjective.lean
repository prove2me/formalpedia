-- Prove2me | Definitions.hex_6c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeMapFiniteEtaleSurjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeMapFiniteEtaleSurjective
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T07:18:16.873616+00:00
-- url     : https://prove2.me/theorems/6cb3bca3-80d4-5d75-988f-31f887aade01
-- title:
--   Exists Hecke Map Finite Etale Surjective
-- statement:
--   Definitions and structural lemmas for Exists Hecke Map Finite Etale Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHeckeMapFiniteEtaleSurjective.lean

import Mathlib
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelNonemptyStatement
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjointPrimeToPSimilitudeStatement
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeMapHarrisTaylorIntegralModelsStatement
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLevelForgettingFiniteEtaleSurjectiveStatement
import Definitions.hex_0f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorHeckeMapCompEqForgetLevelStatement
import Definitions.hex_be.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfCompEtaleSameRelativeDimensionStatement
import Definitions.hex_a0.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIsFiniteOfCompEtaleSurjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
namespace GlobalTheory.UPel.HT.Hecke
end GlobalTheory.UPel.HT.Hecke



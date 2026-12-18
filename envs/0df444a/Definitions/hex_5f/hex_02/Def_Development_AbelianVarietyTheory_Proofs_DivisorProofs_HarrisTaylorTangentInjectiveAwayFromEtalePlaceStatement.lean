-- Prove2me | Definitions.hex_5f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTangentInjectiveAwayFromEtalePlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTangentInjectiveAwayFromEtalePlaceStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T03:33:20.791335+00:00
-- url     : https://prove2.me/theorems/5f02fd37-d818-5825-9998-4a44bd34abd5
-- title:
--   Harris Taylor Tangent Injective Away From Etale Place Statement
-- statement:
--   Definitions and structural lemmas for Harris Taylor Tangent Injective Away From Etale Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorTangentInjectiveAwayFromEtalePlaceStatement.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTangentInjectiveAwayFromEtalePlace
import Mathlib
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberFieldStatement
import Definitions.hex_87.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
open scoped TensorProduct



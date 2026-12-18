-- Prove2me | Definitions.hex_e0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianVarietyOfHalvedPeriodMapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianVarietyOfHalvedPeriodMapStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:45:01.048701+00:00
-- url     : https://prove2.me/theorems/e0f7b9c0-0f78-5471-af3b-9ad17d3ddc45
-- title:
--   Exists Abelian Variety Of Halved Period Map Statement
-- statement:
--   Definitions and structural lemmas for Exists Abelian Variety Of Halved Period Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAbelianVarietyOfHalvedPeriodMapStatement.lean

import Mathlib
import Definitions.hex_fa.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianVarietyOfHalvedPeriodMap
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT



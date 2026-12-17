-- Prove2me | Definitions.hex_a6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexUniformisationHarrisTaylorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexUniformisationHarrisTaylorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:36:54.429732+00:00
-- url     : https://prove2.me/theorems/a6ad68ea-2fd1-5655-a1cb-75d715d2ab4f
-- title:
--   Exists Complex Uniformisation Harris Taylor Statement
-- statement:
--   Definitions and structural lemmas for Exists Complex Uniformisation Harris Taylor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsComplexUniformisationHarrisTaylorStatement.lean

import Mathlib
import Definitions.hex_6e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexUniformisationHarrisTaylor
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



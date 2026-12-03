-- Prove2me | Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcSeriesIntegralAlgebraicOverPowerSeriesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcSeriesIntegralAlgebraicOverPowerSeriesStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T08:20:37.478906+00:00
-- url     : https://prove2.me/theorems/333be88d-4235-525a-ab60-44f8d375f28b
-- title:
--   Exists Arc Series Integral Algebraic Over Power Series Statement
-- statement:
--   Definitions and structural lemmas for Exists Arc Series Integral Algebraic Over Power Series Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsArcSeriesIntegralAlgebraicOverPowerSeriesStatement.lean

import Mathlib
import Definitions.hex_87.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcSeriesIntegralAlgebraicOverPowerSeries
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex



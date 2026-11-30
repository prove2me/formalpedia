-- Prove2me | Definitions.hex_75.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsPushFrStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsPushFrStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-25T03:08:55.17797+00:00
-- url     : https://prove2.me/theorems/75667a22-1bd8-4df4-b2b2-bf2a4351dfe6
-- title:
--   Exists Push Fr Statement
-- statement:
--   Definitions and structural lemmas for Exists Push Fr Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/ExistsPushFrStatement.lean

import Mathlib
import Definitions.hex_01.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsPushFr
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp



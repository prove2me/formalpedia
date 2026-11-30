-- Prove2me | Definitions.hex_08.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioSymmetrySeriesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioSymmetrySeriesStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:56:07.109867+00:00
-- url     : https://prove2.me/theorems/087312b6-8bd1-5e03-ab9f-19354c7d0ca9
-- title:
--   Frame Ratio Symmetry Series Statement
-- statement:
--   Definitions and structural lemmas for Frame Ratio Symmetry Series Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/FrameRatioSymmetrySeriesStatement.lean

import Mathlib
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioSymmetrySeries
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



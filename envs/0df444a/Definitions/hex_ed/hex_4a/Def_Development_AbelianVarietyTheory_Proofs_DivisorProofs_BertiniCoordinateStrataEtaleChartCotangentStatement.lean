-- Prove2me | Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BertiniCoordinateStrataEtaleChartCotangentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BertiniCoordinateStrataEtaleChartCotangentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:58:12.417338+00:00
-- url     : https://prove2.me/theorems/ed4a5a44-d190-5362-8eb5-4aef1309ce68
-- title:
--   Bertini Coordinate Strata Etale Chart Cotangent Statement
-- statement:
--   Definitions and structural lemmas for Bertini Coordinate Strata Etale Chart Cotangent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BertiniCoordinateStrataEtaleChartCotangentStatement.lean

import Mathlib
import Definitions.hex_5d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BertiniCoordinateStrataEtaleChartCotangent
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep



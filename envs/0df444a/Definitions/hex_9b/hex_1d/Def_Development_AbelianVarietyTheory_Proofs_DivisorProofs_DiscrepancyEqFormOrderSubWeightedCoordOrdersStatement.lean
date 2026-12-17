-- Prove2me | Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscrepancyEqFormOrderSubWeightedCoordOrdersStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscrepancyEqFormOrderSubWeightedCoordOrdersStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T04:00:10.175685+00:00
-- url     : https://prove2.me/theorems/9b1d5db5-76e8-549f-bc0e-2a44304114c5
-- title:
--   Discrepancy Eq Form Order Sub Weighted Coord Orders Statement
-- statement:
--   Definitions and structural lemmas for Discrepancy Eq Form Order Sub Weighted Coord Orders Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiscrepancyEqFormOrderSubWeightedCoordOrdersStatement.lean

import Mathlib
import Definitions.hex_1e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscrepancyEqFormOrderSubWeightedCoordOrders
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



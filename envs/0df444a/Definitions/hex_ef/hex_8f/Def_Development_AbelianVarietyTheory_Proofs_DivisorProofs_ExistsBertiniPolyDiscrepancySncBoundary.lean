-- Prove2me | Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBertiniPolyDiscrepancySncBoundary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBertiniPolyDiscrepancySncBoundary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T04:25:31.481492+00:00
-- url     : https://prove2.me/theorems/ef8fa5ef-3a9d-56e6-8efe-e9915b1dd59b
-- title:
--   Exists Bertini Poly Discrepancy Snc Boundary
-- statement:
--   Definitions and structural lemmas for Exists Bertini Poly Discrepancy Snc Boundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBertiniPolyDiscrepancySncBoundary.lean

import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BertiniCoordinateStrataEtaleChartCotangentStatement
import Definitions.hex_52.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncChartSingleEquationStatement
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscrepancyEqFormOrderSubWeightedCoordOrdersStatement
import Definitions.hex_e2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscrepancyLtAdaptedCoordsIndependentFunctionStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Discrepancy
end GlobalTheory.Discrepancy



-- Prove2me | Definitions.hex_c6.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartContinuousFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartContinuousFibreStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T19:29:29.930799+00:00
-- url     : https://prove2.me/theorems/c6bc0a6f-291c-5ad2-a795-5b1478dfcd71
-- title:
--   Period Chart Continuous Fibre Statement
-- statement:
--   Definitions and structural lemmas for Period Chart Continuous Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartContinuousFibreStatement.lean

import Mathlib
import Definitions.hex_84.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartContinuousFibre
import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff



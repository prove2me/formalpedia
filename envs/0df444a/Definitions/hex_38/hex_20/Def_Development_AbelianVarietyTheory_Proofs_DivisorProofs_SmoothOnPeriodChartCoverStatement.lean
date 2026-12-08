-- Prove2me | Definitions.hex_38.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnPeriodChartCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnPeriodChartCoverStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T02:24:50.609478+00:00
-- url     : https://prove2.me/theorems/38202b08-cfee-5c3b-84f7-fef5928beddf
-- title:
--   Smooth On Period Chart Cover Statement
-- statement:
--   Definitions and structural lemmas for Smooth On Period Chart Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOnPeriodChartCoverStatement.lean

import Mathlib
import Definitions.hex_e8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnPeriodChartCover
import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov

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



-- Prove2me | Definitions.hex_e3.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPushforwardMetricWeightsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPushforwardMetricWeightsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:32:11.673358+00:00
-- url     : https://prove2.me/theorems/e3f611f9-8c07-56b2-90ac-b04e50c64723
-- title:
--   Theta Pushforward Metric Weights Statement
-- statement:
--   Definitions and structural lemmas for Theta Pushforward Metric Weights Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaPushforwardMetricWeightsStatement.lean

import Mathlib
import Definitions.hex_be.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPushforwardMetricWeights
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



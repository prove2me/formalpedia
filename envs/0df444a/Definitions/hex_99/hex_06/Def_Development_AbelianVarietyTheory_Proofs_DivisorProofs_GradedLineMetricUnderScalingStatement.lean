-- Prove2me | Definitions.hex_99.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedLineMetricUnderScalingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedLineMetricUnderScalingStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T19:29:46.984882+00:00
-- url     : https://prove2.me/theorems/9906e548-5766-5b4b-9fd7-51a338573982
-- title:
--   Graded Line Metric Under Scaling Statement
-- statement:
--   Definitions and structural lemmas for Graded Line Metric Under Scaling Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedLineMetricUnderScalingStatement.lean

import Mathlib
import Definitions.hex_a7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedLineMetricUnderScaling
import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_e1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionalQuadraticRelations
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackIsometric
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsometric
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



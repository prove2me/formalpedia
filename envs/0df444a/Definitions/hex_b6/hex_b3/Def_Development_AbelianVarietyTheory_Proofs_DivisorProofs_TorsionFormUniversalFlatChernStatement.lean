-- Prove2me | Definitions.hex_b6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFormUniversalFlatChernStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFormUniversalFlatChernStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T19:31:40.497832+00:00
-- url     : https://prove2.me/theorems/b6b3815e-1aa1-54e1-a307-faabdc0916bf
-- title:
--   Torsion Form Universal Flat Chern Statement
-- statement:
--   Definitions and structural lemmas for Torsion Form Universal Flat Chern Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFormUniversalFlatChernStatement.lean

import Mathlib
import Definitions.hex_b7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFormUniversalFlatChern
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



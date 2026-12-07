-- Prove2me | Definitions.hex_52.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopFormIntegralDegree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopFormIntegralDegree
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T19:26:34.274859+00:00
-- url     : https://prove2.me/theorems/522521fc-cada-5a1d-9255-5e77b28e15ce
-- title:
--   Top Form Integral Degree
-- statement:
--   Definitions and structural lemmas for Top Form Integral Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopFormIntegralDegree.lean

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_25.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralOfEqMul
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
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaTop
end GlobalTheory.ThetaTop



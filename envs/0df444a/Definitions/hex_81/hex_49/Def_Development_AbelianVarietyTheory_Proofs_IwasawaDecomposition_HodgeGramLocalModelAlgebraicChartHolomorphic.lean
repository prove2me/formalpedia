-- Prove2me | Definitions.hex_81.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeGramLocalModelAlgebraicChartHolomorphic
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeGramLocalModelAlgebraicChartHolomorphic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:04:02.421558+00:00
-- url     : https://prove2.me/theorems/81499fd3-8eb7-5dd8-b54e-8e6ec4c4d2c8
-- title:
--   Hodge Gram Local Model Algebraic Chart Holomorphic
-- statement:
--   Definitions and structural lemmas for Hodge Gram Local Model Algebraic Chart Holomorphic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeGramLocalModelAlgebraicChartHolomorphic.lean

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_86.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAnalyticFlagDomainFrameLiftAlgebraicChartStatement
import Definitions.hex_3f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicInvertibleFrameCoordinatesStatement
import Definitions.hex_5d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricGramHolomorphicFrameFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
namespace GlobalTheory.PointChern
end GlobalTheory.PointChern



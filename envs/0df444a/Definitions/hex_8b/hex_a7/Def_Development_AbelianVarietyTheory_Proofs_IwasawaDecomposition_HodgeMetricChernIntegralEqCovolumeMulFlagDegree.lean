-- Prove2me | Definitions.hex_8b.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricChernIntegralEqCovolumeMulFlagDegree
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricChernIntegralEqCovolumeMulFlagDegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:04:45.54679+00:00
-- url     : https://prove2.me/theorems/8ba794a6-f9eb-5d54-90f4-26a00163c760
-- title:
--   Hodge Metric Chern Integral Eq Covolume Mul Flag Degree
-- statement:
--   Definitions and structural lemmas for Hodge Metric Chern Integral Eq Covolume Mul Flag Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricChernIntegralEqCovolumeMulFlagDegree.lean

import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_25.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralOfEqMul
import Definitions.hex_79.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointwiseHodge
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralPointPolyCovol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
namespace GlobalTheory.LieBase
end GlobalTheory.LieBase



-- Prove2me | Definitions.hex_fc.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricEqConstMulRiemannFormOnExpChart
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricEqConstMulRiemannFormOnExpChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:59:25.403487+00:00
-- url     : https://prove2.me/theorems/fc6e9b96-0814-5342-ac24-154b5a737bdf
-- title:
--   Hodge Metric Eq Const Mul Riemann Form On Exp Chart
-- statement:
--   Definitions and structural lemmas for Hodge Metric Eq Const Mul Riemann Form On Exp Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricEqConstMulRiemannFormOnExpChart.lean

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_bc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPoint
import Definitions.hex_7f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricUniformisationSmoothOnInterior
import Definitions.hex_54.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPreconnectedPolydiscFirstCoordsNeZeroStatement
import Definitions.hex_62.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalFramesSameComponentNearChartStatement
import Definitions.hex_a4.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagonalRiemannFormOrthonormalFrameStatement
import Definitions.hex_34.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricFrameEqRiemannFormAtInteriorPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Matrix
open scoped ComplexOrder Topology
open GlobalTheory.ShFam.Hor GlobalTheory.CxPts
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.ShFam.Hor.LogCh
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ArcQ GlobalTheory.FrameNormLie GlobalTheory.HodgeSmooth
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HodgeChart
end GlobalTheory.HodgeChart



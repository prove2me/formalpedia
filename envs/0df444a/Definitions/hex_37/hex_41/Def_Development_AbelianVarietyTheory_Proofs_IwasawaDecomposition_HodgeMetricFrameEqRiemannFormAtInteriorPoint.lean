-- Prove2me | Definitions.hex_37.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricFrameEqRiemannFormAtInteriorPoint
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricFrameEqRiemannFormAtInteriorPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:24:21.547774+00:00
-- url     : https://prove2.me/theorems/3741ee9b-65ba-5c16-ba48-611f9580d611
-- title:
--   Hodge Metric Frame Eq Riemann Form At Interior Point
-- statement:
--   Definitions and structural lemmas for Hodge Metric Frame Eq Riemann Form At Interior Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricFrameEqRiemannFormAtInteriorPoint.lean

import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_bc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPoint
import Definitions.hex_7f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricUniformisationSmoothOnInterior
import Definitions.hex_39.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExponentialModelFiberOfUniformisationExp
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolomorphicUniformisationExpModelFiber
import Definitions.hex_bd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpModelFiberEqOneIffMemPeriodLattice
import Definitions.hex_e9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilPairingExpModelFiberEqAlternatingForm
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
namespace GlobalTheory.HodgeInteriorGram
end GlobalTheory.HodgeInteriorGram



-- Prove2me | Definitions.hex_9f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHodgeMetricPeriodChartAtBoundaryPoint
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHodgeMetricPeriodChartAtBoundaryPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:09:39.19946+00:00
-- url     : https://prove2.me/theorems/9ff2d606-16be-5e67-af9b-f361ad79fbc0
-- title:
--   Exists Hodge Metric Period Chart At Boundary Point
-- statement:
--   Definitions and structural lemmas for Exists Hodge Metric Period Chart At Boundary Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHodgeMetricPeriodChartAtBoundaryPoint.lean

import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_6a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodChartHodgeMetricGenericFibreStatement
import Definitions.hex_6b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicEigenFrameDirsInExpChartStatement
import Definitions.hex_45.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicChartOfExpChartGenericFibreStatement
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
open Matrix
open scoped ComplexOrder Topology
open GlobalTheory.ShFam.Hor GlobalTheory.CxPts
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LieBase.HodgeChart
end GlobalTheory.LieBase.HodgeChart



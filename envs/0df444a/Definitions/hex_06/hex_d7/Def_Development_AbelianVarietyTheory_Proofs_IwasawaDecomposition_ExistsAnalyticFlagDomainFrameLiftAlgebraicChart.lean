-- Prove2me | Definitions.hex_06.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAnalyticFlagDomainFrameLiftAlgebraicChart
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAnalyticFlagDomainFrameLiftAlgebraicChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:56:51.952185+00:00
-- url     : https://prove2.me/theorems/06d769ba-d14f-5219-8085-3f1c1a2e9474
-- title:
--   Exists Analytic Flag Domain Frame Lift Algebraic Chart
-- statement:
--   Definitions and structural lemmas for Exists Analytic Flag Domain Frame Lift Algebraic Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAnalyticFlagDomainFrameLiftAlgebraicChart.lean

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_7f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricUniformisationSmoothOnInterior
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtEqOfPtOfFrameEq
import Definitions.hex_77.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicChartLiftHolomorphicPeriodMapsStatement
import Definitions.hex_a5.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodMapMemberEqFramePeriodMapLinearChangeStatement
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAnalyticFrameFamilyOfHolomorphicPeriodMapsStatement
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
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LieBase
end GlobalTheory.LieBase



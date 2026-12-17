-- Prove2me | Definitions.hex_69.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricLieGramIsGoodMumford
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricLieGramIsGoodMumford
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:39:05.301915+00:00
-- url     : https://prove2.me/theorems/69508d77-dec5-56ac-bf66-fefbf9786309
-- title:
--   Hodge Metric Lie Gram Is Good Mumford
-- statement:
--   Definitions and structural lemmas for Hodge Metric Lie Gram Is Good Mumford, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricLieGramIsGoodMumford.lean

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_41.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordGoodGrowthBoundCongrGermGramStatement
import Definitions.hex_f9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvHodgeMetricGramMumfordGoodGrowthBoundaryChartStatement
import Definitions.hex_51.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordGoodGrowthBoundFrameChangeOrthogonalSummaStatement
import Definitions.hex_78.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHodgeMetricPeriodChartAtBoundaryPointStatement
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
open Matrix
open scoped ComplexOrder Topology
namespace GlobalTheory.LieBaseGood
end GlobalTheory.LieBaseGood



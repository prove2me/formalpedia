-- Prove2me | Definitions.hex_fa.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalBiextensionsRelatedOfTripleMapOverId
-- name    : Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalBiextensionsRelatedOfTripleMapOverId
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:36:32.390219+00:00
-- url     : https://prove2.me/theorems/fa3ecd71-a656-5b9a-ad92-ee0e38685173
-- title:
--   Formal Biextensions Related Of Triple Map Over Id
-- statement:
--   Definitions and structural lemmas for Formal Biextensions Related Of Triple Map Over Id, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/FormalBiextensionsRelatedOfTripleMapOverId.lean

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_b0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AdjointnessSeriesTransportFramesStatement
import Definitions.hex_28.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FirstPartialLawPushAlongTripleMapStatement
import Definitions.hex_bc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_SecondPartialLawPushAlongTripleMapStatement
import Definitions.hex_22.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FamSyPushStatement
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_PushChartStatement
import Definitions.hex_75.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsPushFrStatement
import Definitions.hex_c0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGroupIsoCubicalIsoOfTripleMapIdStatement
import Definitions.hex_75.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartsWithFramesRelatedAllOrdersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp
namespace GlobalTheory.ChartCmp
end GlobalTheory.ChartCmp



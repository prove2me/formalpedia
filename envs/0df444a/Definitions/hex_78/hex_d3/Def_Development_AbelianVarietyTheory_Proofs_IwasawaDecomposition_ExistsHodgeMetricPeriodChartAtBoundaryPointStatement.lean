-- Prove2me | Definitions.hex_78.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHodgeMetricPeriodChartAtBoundaryPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHodgeMetricPeriodChartAtBoundaryPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:53:12.341271+00:00
-- url     : https://prove2.me/theorems/78d38ce9-dd88-5237-93b8-dff63d927e56
-- title:
--   Exists Hodge Metric Period Chart At Boundary Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Hodge Metric Period Chart At Boundary Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHodgeMetricPeriodChartAtBoundaryPointStatement.lean

import Mathlib
import Definitions.hex_9f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHodgeMetricPeriodChartAtBoundaryPoint
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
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



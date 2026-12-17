-- Prove2me | Definitions.hex_8c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricEqConstMulRiemannFormOnExpChartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricEqConstMulRiemannFormOnExpChartStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:15:43.838227+00:00
-- url     : https://prove2.me/theorems/8c2295d9-c3a5-51eb-91ca-35bb1b310055
-- title:
--   Hodge Metric Eq Const Mul Riemann Form On Exp Chart Statement
-- statement:
--   Definitions and structural lemmas for Hodge Metric Eq Const Mul Riemann Form On Exp Chart Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricEqConstMulRiemannFormOnExpChartStatement.lean

import Mathlib
import Definitions.hex_fc.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricEqConstMulRiemannFormOnExpChart
import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_bc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPoint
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
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.ShFam.Hor.LogCh
attribute [local instance] Over.cartesianMonoidalCategory



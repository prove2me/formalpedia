-- Prove2me | Definitions.hex_c0.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicChartLiftHolomorphicPeriodMaps
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicChartLiftHolomorphicPeriodMaps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:39:59.880049+00:00
-- url     : https://prove2.me/theorems/c04c7380-27d6-50c1-8f39-7cfd3d39a5e6
-- title:
--   Algebraic Chart Lift Holomorphic Period Maps
-- statement:
--   Definitions and structural lemmas for Algebraic Chart Lift Holomorphic Period Maps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraicChartLiftHolomorphicPeriodMaps.lean

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_7f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricUniformisationSmoothOnInterior
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtEqOfPtOfFrameEq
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



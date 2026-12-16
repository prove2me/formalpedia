-- Prove2me | Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicFrameFamilyChartCoordinatesHolomorphiStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicFrameFamilyChartCoordinatesHolomorphiStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:59:08.45788+00:00
-- url     : https://prove2.me/theorems/15c62a13-b6b9-5fa4-adfd-d24285934700
-- title:
--   Holomorphic Frame Family Chart Coordinates Holomorphi Statement
-- statement:
--   Definitions and structural lemmas for Holomorphic Frame Family Chart Coordinates Holomorphi Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HolomorphicFrameFamilyChartCoordinatesHolomorphiStatement.lean

import Mathlib
import Definitions.hex_c8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicFrameFamilyChartCoordinatesHolomorphi
import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open scoped ComplexOrder Topology
open ReciprocityTheory.L2DbarEstimates (V)
open ReciprocityTheory.ChartRestriction.G.FD (Frame mat)



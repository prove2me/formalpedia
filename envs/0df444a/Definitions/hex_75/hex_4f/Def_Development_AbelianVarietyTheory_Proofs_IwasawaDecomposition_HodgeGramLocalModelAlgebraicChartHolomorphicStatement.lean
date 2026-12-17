-- Prove2me | Definitions.hex_75.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeGramLocalModelAlgebraicChartHolomorphicStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeGramLocalModelAlgebraicChartHolomorphicStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:31:34.601433+00:00
-- url     : https://prove2.me/theorems/754f5c94-adce-5a4c-a689-191e65f60bab
-- title:
--   Hodge Gram Local Model Algebraic Chart Holomorphic Statement
-- statement:
--   Definitions and structural lemmas for Hodge Gram Local Model Algebraic Chart Holomorphic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeGramLocalModelAlgebraicChartHolomorphicStatement.lean

import Mathlib
import Definitions.hex_81.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeGramLocalModelAlgebraicChartHolomorphic
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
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



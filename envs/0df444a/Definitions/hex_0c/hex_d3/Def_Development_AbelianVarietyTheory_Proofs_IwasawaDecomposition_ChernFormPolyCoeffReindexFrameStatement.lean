-- Prove2me | Definitions.hex_0c.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernFormPolyCoeffReindexFrameStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernFormPolyCoeffReindexFrameStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:22:17.896607+00:00
-- url     : https://prove2.me/theorems/0cd3a4d5-e812-5c15-b849-12a55dd78145
-- title:
--   Chern Form Poly Coeff Reindex Frame Statement
-- statement:
--   Definitions and structural lemmas for Chern Form Poly Coeff Reindex Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernFormPolyCoeffReindexFrameStatement.lean

import Mathlib
import Definitions.hex_b3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernFormPolyCoeffReindexFrame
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
open scoped ComplexOrder



-- Prove2me | Definitions.hex_2d.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefEqConjTransposeMulSelfOfIsUnitDetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefEqConjTransposeMulSelfOfIsUnitDetStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:50:37.46329+00:00
-- url     : https://prove2.me/theorems/2dcee865-6395-5d7b-980e-f609cbee47cf
-- title:
--   Pos Def Eq Conj Transpose Mul Self Of Is Unit Det Statement
-- statement:
--   Definitions and structural lemmas for Pos Def Eq Conj Transpose Mul Self Of Is Unit Det Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefEqConjTransposeMulSelfOfIsUnitDetStatement.lean

import Mathlib
import Definitions.hex_e6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefEqConjTransposeMulSelfOfIsUnitDet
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



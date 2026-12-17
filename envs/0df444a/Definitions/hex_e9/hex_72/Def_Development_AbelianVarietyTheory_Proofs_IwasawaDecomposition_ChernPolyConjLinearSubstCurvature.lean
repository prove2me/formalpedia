-- Prove2me | Definitions.hex_e9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyConjLinearSubstCurvature
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyConjLinearSubstCurvature
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:52:19.550789+00:00
-- url     : https://prove2.me/theorems/e9721a4b-06d2-5ee9-bef7-4408022c1664
-- title:
--   Chern Poly Conj Linear Subst Curvature
-- statement:
--   Definitions and structural lemmas for Chern Poly Conj Linear Subst Curvature, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyConjLinearSubstCurvature.lean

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
namespace GlobalTheory.ChernConj
end GlobalTheory.ChernConj



-- Prove2me | Definitions.hex_df.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffLinearSubstEqAbsDetSqMul
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffLinearSubstEqAbsDetSqMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:49:05.35839+00:00
-- url     : https://prove2.me/theorems/df81aa55-ddd1-5dc5-b31c-98307c8573e3
-- title:
--   Top Degree Form Coeff Linear Subst Eq Abs Det Sq Mul
-- statement:
--   Definitions and structural lemmas for Top Degree Form Coeff Linear Subst Eq Abs Det Sq Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffLinearSubstEqAbsDetSqMul.lean

import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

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
noncomputable section
namespace GlobalTheory.GoodMetric
section Subst
variable {n : ℕ}
namespace LinSubst
def rowSel (c : Fin n → Fin n) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i => Pi.single (c i) 1
end LinSubst
open LinSubst
end Subst
end GlobalTheory.GoodMetric



-- Prove2me | solution 1 for GlobalTheory.FrameGam.unit_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:11:32.129697+00:00
-- url     : https://prove2.me/submissions/923b1e96-27e4-4e12-81c1-d049a0adfc31

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_4c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExpFourClauses
import Definitions.hex_5c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_PeriodTorusIsTorusAtFrame
import Definitions.hex_4e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodCoordinatesQuadraticRelationStatement
import Definitions.hex_20.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffinePeriodCoordinateStatement
import Definitions.hex_53.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffinePeriodCoordinateConjStatement
import Definitions.hex_4b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixOfLatticeEndomorphismStatement
import Definitions.hex_4d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneOfTraceFormPreservedStatement
import Definitions.hex_a1.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriangularFrameEigenScalarStatement
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramInvariantUnderGroupAction
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_8a.hex_ef.Thm_GlobalTheory_T_norm_one_of_trace_form_preserved


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameGam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.FrameGam
theorem _root_.solution (X : Data E r) (hr : 0 < r) (ζ : E)
    (h : ∀ u ∈ X.Λ, ∀ v ∈ X.Λ, Algebra.trace ℚ E (-X.ξ0 * (ζ * cc ζ * herm X.Gm u v)) =
      Algebra.trace ℚ E (-X.ξ0 * herm X.Gm u v)) : ζ * cc ζ = 1 :=
  GlobalTheory.T.norm_one_of_trace_form_preserved E r X hr ζ h
end GlobalTheory.FrameGam

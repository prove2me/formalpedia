-- Prove2me | solution 1 for PositivityTheory.Xgf.TwoTangentVectors.retraction_two_tangent_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:06:23.406571+00:00
-- url     : https://prove2.me/submissions/e199fca7-8eb2-495b-ab28-2115d5e5201e

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_c5.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExpRowsPf
import Definitions.hex_21.hex_bc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RetractionTwoProjectionOne
import Theorems.hex_4b.hex_38.Thm_PositivityTheory_Xgf_TwoTangentVectors_retraction_two_projection_one
import Theorems.hex_de.hex_41.Thm_PositivityTheory_Xgf_TwoTangentVectors_retraction_two_projection_two
import Theorems.hex_2e.hex_b2.Thm_PositivityTheory_Xgf_TwoTangentVectors_scale0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.TwoTangentVectors
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] (x : Sp ℂ ⟶ X)
namespace PositivityTheory.Xgf.TwoTangentVectors
theorem _root_.solution {v v' : epsAt x ⟶ G} (hv : IsTanAt G x v) : retractionTwo x ≫ V2 x v v' = v' := by
  rw [V2, comp_mul, ← Category.assoc, ← Category.assoc, retraction_two_projection_one, retraction_two_projection_two, Category.id_comp, scale0 x hv,
    _root_.one_mul]
end PositivityTheory.Xgf.TwoTangentVectors

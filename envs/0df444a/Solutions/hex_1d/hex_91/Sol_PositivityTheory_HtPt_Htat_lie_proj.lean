-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.lie_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:44:32.904754+00:00
-- url     : https://prove2.me/submissions/c895b0be-547e-4d25-b895-c332e0e769b5

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Definitions.hex_f6.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothGroupTangentLiftStatement
import Definitions.hex_da.hex_87.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieA
import Definitions.hex_57.hex_0c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieB
import Definitions.hex_ec.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLie
import Theorems.hex_d4.hex_71.Thm_PositivityTheory_HtPt_Htat_Lie_SmChart_lieChart
import Theorems.hex_dd.hex_36.Thm_PositivityTheory_HtPt_Htat_Lie_exists_cover
import Theorems.hex_25.hex_b5.Thm_PositivityTheory_HtPt_Htat_Lie_isBaseChange_lie
import Theorems.hex_30.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_lieModel_finite_projective
import Theorems.hex_36.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFin
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar
namespace PositivityTheory.HtPt.Htat
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] [Smooth G.hom] (R : Type) [CommRing R] (x : Spec (CommRingCat.of R) ⟶ S) (L : Type) [AddCommGroup L] [Module R L] (M : LieModel G x L), Module.Finite R L ∧ Module.Projective R L ∧ ∀ (R' : Type) [CommRing R'] [Algebra R R'] (L' : Type) [AddCommGroup L'] [Module R' L'] [Module R L'] [IsScalarTower R R' L'] (M' : LieModel G (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ x) L') (β : L →ₗ[R] L'), (∀ e, (M'.pt (β e)).left = Spec.map (CommRingCat.ofHom (dualMap (algebraMap R R'))) ≫ (M.pt e).left) → IsBaseChange R' β := by
  intro S G _ _ R _ x L _ _ M
  obtain ⟨J, _, f, hf, hch⟩ := Lie.exists_cover (G := G) x
  obtain ⟨h1, h2⟩ := lieModel_finite_projective S G R x J f hf (fun i => (hch i).lieChart) L M
  exact ⟨h1, h2, fun R' _ _ L' _ _ _ _ M' β hβ => Lie.isBaseChange_lie x M R' L' M' β hβ⟩
end PositivityTheory.HtPt.Htat

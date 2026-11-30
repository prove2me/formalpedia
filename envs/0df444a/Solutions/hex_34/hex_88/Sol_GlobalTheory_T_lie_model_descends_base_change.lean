-- Prove2me | solution 1 for GlobalTheory.T.lie_model_descends_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:43:37.459656+00:00
-- url     : https://prove2.me/submissions/c77220a9-7943-4190-8dc0-7cd6ffdf9766

import Mathlib
import Definitions.hex_03.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelDescendsBaseChange
import Definitions.hex_96.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecStalkSpecializesComp
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_ed.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelDescendsBaseChangeStatement
import Theorems.hex_f5.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_LieBaseChange_exists_isBaseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieStalk
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G] [Smooth G.hom] (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R'] (x : Sp R ⟶ S) (E' : Type) [AddCommGroup E'] [Module R' E'] [Module R E'] [IsScalarTower R R' E'] (M' : LieModel G (spMap (algebraMap R R') ≫ x) E'), ∃ (E : Type) (_ : AddCommGroup E) (_ : Module R E) (M : LieModel G x E) (j : E →ₗ[R] E'), IsBaseChange R' j ∧ ∀ e, (M'.pt (j e)).left = spMap (dualMap (algebraMap R R')) ≫ (M.pt e).left := by
  first | exact @GlobalTheory.CompanionTheory.Ar.LieBaseChange.exists_isBaseChange | exact GlobalTheory.CompanionTheory.Ar.LieBaseChange.exists_isBaseChange | (intros; apply GlobalTheory.CompanionTheory.Ar.LieBaseChange.exists_isBaseChange <;> assumption)
end _root_.GlobalTheory.T

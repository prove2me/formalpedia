-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.isEigVec_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:48:45.734187+00:00
-- url     : https://prove2.me/submissions/f10801b6-a174-4958-aece-3bf056ebcd0f

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_b9.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenTangentsPullback
import Theorems.hex_75.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_tanEquiv_apply
import Theorems.hex_78.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_isTanAt_iff
import Theorems.hex_c9.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_eps_left_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


attribute [local simp] GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.tanEquiv_apply

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f : S' ⟶ S}
  {φ : G'.left ⟶ G.left} {R : Type} [CommRing R]
variable {O : Type} [CommRing O]
namespace GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
theorem _root_.solution (h : IsGrpPullback G' G f φ) (act' : OAct O G') (act : OAct O G)
    (hact : ∀ a, (act'.act a).left ≫ φ = φ ≫ (act.act a).left) (y : Sp R ⟶ S') (τ : O →+* R) (v : epsAt y ⟶ G') :
    IsEigVec act (y ≫ f) τ (tanMap h y v) ↔ IsEigVec act' y τ v := by
  have key : ∀ a, tanMap h y v ≫ act.act a = tanMap h y (v ≫ act'.act a) := fun a => by
    apply Over.OverMorphism.ext
    change (v.left ≫ φ) ≫ (act.act a).left = (v.left ≫ (act'.act a).left) ≫ φ
    rw [Category.assoc, Category.assoc, hact]
  unfold IsEigVec
  rw [isTanAt_iff]
  refine and_congr_right fun _ => forall_congr' fun a => ?_
  rw [key]
  exact eps_left_iff h y (τ a) _ _
end GlobalTheory.CompanionTheory.Ar.LocFn.Transfer

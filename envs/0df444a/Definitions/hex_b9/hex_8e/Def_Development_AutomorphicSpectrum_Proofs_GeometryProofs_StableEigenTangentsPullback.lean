-- Prove2me | Definitions.hex_b9.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenTangentsPullback
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenTangentsPullback
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:30:06.306635+00:00
-- url     : https://prove2.me/theorems/b98e88ad-72e2-4fa9-957c-29b4e7a8679d
-- title:
--   Stable Eigen Tangents Pullback
-- statement:
--   Definitions and structural lemmas for Stable Eigen Tangents Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StableEigenTangentsPullback.lean

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f : S' ⟶ S}
  {φ : G'.left ⟶ G.left} {R : Type} [CommRing R]
def pushAt (h : IsGrpPullback G' G f φ) {T : Over S'} (v : T ⟶ G') : Over.mk (T.hom ≫ f) ⟶ G :=
  Over.homMk (v.left ≫ φ) (by
    change (v.left ≫ φ) ≫ G.hom = T.hom ≫ f
    rw [Category.assoc, h.1.w, ← Category.assoc, Over.w v])
def tanMap (h : IsGrpPullback G' G f φ) (y : Sp R ⟶ S') (v : epsAt y ⟶ G') : epsAt (y ≫ f) ⟶ G :=
  Over.homMk (v.left ≫ φ) (by
    change (v.left ≫ φ) ≫ G.hom = spMap (algebraMap R (DualNumber R)) ≫ y ≫ f
    rw [Category.assoc, h.1.w, ← Category.assoc]
    have := Over.w v
    change v.left ≫ G'.hom = spMap (algebraMap R (DualNumber R)) ≫ y at this
    rw [this, Category.assoc])
@[simp] theorem tanMap_left (h : IsGrpPullback G' G f φ) (y : Sp R ⟶ S') (v : epsAt y ⟶ G') :
    (tanMap h y v).left = v.left ≫ φ := rfl
def rebase₂ (y : Sp R ⟶ S') (f : S' ⟶ S) : epsAt (y ≫ f) ⟶ Over.mk ((epsAt y).hom ≫ f) :=
  Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ (spMap (algebraMap R (DualNumber R)) ≫ y) ≫ f = spMap (algebraMap R (DualNumber R)) ≫ y ≫ f
    rw [Category.id_comp, Category.assoc])
theorem tanMap_eq (h : IsGrpPullback G' G f φ) (y : Sp R ⟶ S') (v : epsAt y ⟶ G') :
    tanMap h y v = rebase₂ y f ≫ pushAt h v := by
  apply Over.OverMorphism.ext
  change v.left ≫ φ = 𝟙 _ ≫ v.left ≫ φ
  rw [Category.id_comp]
theorem tanMap_mul (h : IsGrpPullback G' G f φ) (y : Sp R ⟶ S') (a b : epsAt y ⟶ G') :
    tanMap h y (a * b) = tanMap h y a * tanMap h y b := by
  rw [tanMap_eq, tanMap_eq, tanMap_eq, ← MonObj.comp_mul]
  congr 1
  apply Over.OverMorphism.ext
  exact (h.2 _ a b (pushAt h a) (pushAt h b) rfl rfl).symm
theorem left_eq_of_comp (h : IsGrpPullback G' G f φ) {Z : Scheme.{0}} {a b : Z ⟶ G'.left}
    (h₁ : a ≫ φ = b ≫ φ) (h₂ : a ≫ G'.hom = b ≫ G'.hom) : a = b :=
  h.1.hom_ext h₁ h₂
theorem tanMap_injective (h : IsGrpPullback G' G f φ) (y : Sp R ⟶ S') : Function.Injective (tanMap h y) := by
  intro a b e
  apply Over.OverMorphism.ext
  refine left_eq_of_comp h (congrArg (fun z => z.left) e) ?_
  rw [Over.w a, Over.w b]
theorem tanMap_surjective (h : IsGrpPullback G' G f φ) (y : Sp R ⟶ S') : Function.Surjective (tanMap h y) := by
  intro w
  have hw : w.left ≫ G.hom = (spMap (algebraMap R (DualNumber R)) ≫ y) ≫ f := by
    rw [Category.assoc]; exact Over.w w
  refine ⟨Over.homMk (h.1.lift _ _ hw) (h.1.lift_snd _ _ hw), ?_⟩
  apply Over.OverMorphism.ext
  exact h.1.lift_fst _ _ hw
def tanEquiv (h : IsGrpPullback G' G f φ) (y : Sp R ⟶ S') : (epsAt y ⟶ G') ≃* (epsAt (y ≫ f) ⟶ G) :=
  { Equiv.ofBijective (tanMap h y) ⟨tanMap_injective h y, tanMap_surjective h y⟩ with
    map_mul' := tanMap_mul h y }
variable {O : Type} [CommRing O]
end GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
namespace GlobalTheory.CompanionTheory.Ar.LocFn
open Transfer
end GlobalTheory.CompanionTheory.Ar.LocFn



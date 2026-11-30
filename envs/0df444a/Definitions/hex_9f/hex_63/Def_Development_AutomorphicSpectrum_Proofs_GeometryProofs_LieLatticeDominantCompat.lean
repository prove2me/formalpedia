-- Prove2me | Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:48:40.81196+00:00
-- url     : https://prove2.me/theorems/9f63859d-e0e2-51b7-b11b-dc397b7fa579
-- title:
--   Lie Lattice Dominant Compat
-- statement:
--   Definitions and structural lemmas for Lie Lattice Dominant Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieLatticeDominantCompat.lean

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_3d.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFreeOverLocalRingStatement
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_32.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_LieCarrier_dualMap_epsMul
import Theorems.hex_6a.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_LieCarrier_tan_ext
import Theorems.hex_da.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_LieEx_isTanAt_iff
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_09.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_isTanAt_iff
import Theorems.hex_4e.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_tan_ext
import Theorems.hex_c8.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_ValAt_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.LiePull
section BC
variable {S : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
theorem tan_pull {G : Over S} [GrpObj G] (φ : R →+* R') (x : Sp R ⟶ S) (x' : Sp R' ⟶ S)
    (h : Spec.map (CommRingCat.ofHom φ) ≫ x = x') (v : epsAt x ⟶ G) (hv : IsTanAt G x v) :
    IsTanAt G x' (LieCarrier.epsHom φ x x' h ≫ v) := by
  let u : Over.mk x' ⟶ Over.mk x := Over.homMk (Spec.map (CommRingCat.ofHom φ)) h
  have e : (LieEx.zsec x' : _ ⟶ LieEx.ob x' R') ≫ LieCarrier.epsHom φ x x' h = u ≫ LieEx.zsec x := by
    apply Over.OverMorphism.ext
    show Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    refine RingHom.ext fun a => ?_
    simp [dualMap]
  refine (LieEx.isTanAt_iff x' G _).2 ?_
  rw [← Category.assoc, e, Category.assoc, (LieEx.isTanAt_iff x G _).1 hv, MonObj.comp_one]
end BC
section Ext
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {Ω : Type} [Field Ω]
  {ξ : Sp Ω ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E] {A : Type} [CommRing A]
def Ext (g : A →+* Ω) (x : Sp A ⟶ X) (M : LieModel G ξ E) (e : E) (v : epsAt x ⟶ G) : Prop :=
  IsTanAt G x v ∧ (M.pt e).left = Spec.map (CommRingCat.ofHom (dualMap g)) ≫ v.left
variable {g : A →+* Ω} {x : Sp A ⟶ X} {M : LieModel G ξ E}
theorem Ext.unique (hg : Function.Injective g) {e : E} {v v' : epsAt x ⟶ G} (hv : Ext g x M e v)
    (hv' : Ext g x M e v') : v = v' :=
  LieCarrier.tan_ext g hg _ v v' hv.1 hv'.1 (hv.2.symm.trans hv'.2)
theorem Ext.mul (hx : Spec.map (CommRingCat.ofHom g) ≫ x = ξ) {e e' : E} {v v' : epsAt x ⟶ G}
    (hv : Ext g x M e v) (hv' : Ext g x M e' v') : Ext g x M (e + e') (v * v') := by
  refine ⟨(LieEx.isTanAt_iff _ G _).2 ?_, ?_⟩
  · rw [MonObj.comp_mul, (LieEx.isTanAt_iff _ G _).1 hv.1, (LieEx.isTanAt_iff _ G _).1 hv'.1, _root_.mul_one]
  · have e1 : M.pt e = LieCarrier.epsHom g x ξ hx ≫ v := Over.OverMorphism.ext hv.2
    have e2 : M.pt e' = LieCarrier.epsHom g x ξ hx ≫ v' := Over.OverMorphism.ext hv'.2
    have : M.pt (e + e') = LieCarrier.epsHom g x ξ hx ≫ (v * v') := by
      rw [M.add, MonObj.comp_mul, e1, e2]
    exact congrArg CommaMorphism.left this
theorem Ext.smul {e : E} {v : epsAt x ⟶ G} (hv : Ext g x M e v) (c : A) :
    Ext g x M (g c • e) (LieEx.hom x (c • (LinearMap.id : A →ₗ[A] A)) ≫ v) := by
  refine ⟨(LieEx.isTanAt_iff _ G _).2 ?_, ?_⟩
  · rw [← Category.assoc, LieEx.zsec_hom]
    exact (LieEx.isTanAt_iff _ G _).1 hv.1
  · change (M.pt (g c • e)).left = Spec.map (CommRingCat.ofHom (dualMap g)) ≫
      Spec.map (CommRingCat.ofHom (epsMul c)) ≫ v.left
    rw [M.smul, hv.2]
    have : Spec.map (CommRingCat.ofHom (epsMul (g c))) ≫ Spec.map (CommRingCat.ofHom (dualMap g)) =
        Spec.map (CommRingCat.ofHom (dualMap g)) ≫ Spec.map (CommRingCat.ofHom (epsMul c)) := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        LieCarrier.dualMap_epsMul]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v.left) this).trans (Category.assoc _ _ _))
theorem Ext.zero (hx : Spec.map (CommRingCat.ofHom g) ≫ x = ξ) : Ext g x M 0 (1 : epsAt x ⟶ G) := by
  refine ⟨(LieEx.isTanAt_iff x G _).2 (MonObj.comp_one _), ?_⟩
  have h0 : M.pt 0 = 1 := by
    have := M.add 0 0
    rw [add_zero] at this
    exact left_eq_mul.1 this
  have : M.pt 0 = LieCarrier.epsHom g x ξ hx ≫ (1 : epsAt x ⟶ G) := by rw [h0, MonObj.comp_one]
  exact congrArg CommaMorphism.left this
def extLat (hx : Spec.map (CommRingCat.ofHom g) ≫ x = ξ) (M : LieModel G ξ E) : AddSubgroup E where
  carrier := {e | ∃ v, Ext g x M e v}
  add_mem' := fun ⟨v, hv⟩ ⟨v', hv'⟩ => ⟨_, hv.mul hx hv'⟩
  zero_mem' := ⟨_, Ext.zero hx⟩
  neg_mem' := fun {e} ⟨v, hv⟩ => ⟨_, by simpa using hv.smul (-1)⟩
def ExtE (hx : Spec.map (CommRingCat.ofHom g) ≫ x = ξ) (M : LieModel G ξ E) : Type := ↥(extLat hx M)
variable {hx : Spec.map (CommRingCat.ofHom g) ≫ x = ξ}
instance : AddCommGroup (ExtE hx M) := inferInstanceAs (AddCommGroup ↥(extLat hx M))
def val : ExtE hx M →+ E := (extLat hx M).subtype
theorem val_inj : Function.Injective (val : ExtE hx M →+ E) := Subtype.val_injective
theorem smul_mem (c : A) (y : ExtE hx M) : g c • val y ∈ extLat hx M :=
  let ⟨_, hv⟩ := y.2
  ⟨_, hv.smul c⟩
instance : SMul A (ExtE hx M) := ⟨fun c y => ⟨g c • val y, smul_mem c y⟩⟩
theorem val_smul (c : A) (y : ExtE hx M) : val (c • y) = g c • val y := rfl
instance : Module A (ExtE hx M) where
  one_smul y := val_inj (by rw [val_smul, map_one, one_smul])
  mul_smul a b y := val_inj (by simp only [val_smul, map_mul, mul_smul])
  smul_zero a := val_inj (by simp [val_smul])
  smul_add a y z := val_inj (by simp [val_smul, smul_add])
  add_smul a b y := val_inj (by simp [val_smul, add_smul])
  zero_smul y := val_inj (by simp [val_smul])
theorem val_spec (y : ExtE hx M) : ∃ v, Ext g x M (val y) v := y.2
def vec (y : ExtE hx M) : epsAt x ⟶ G := (val_spec y).choose
theorem vec_spec (y : ExtE hx M) : Ext g x M (val y) (vec y) := (val_spec y).choose_spec
def extModel (hg : Function.Injective g) (hx : Spec.map (CommRingCat.ofHom g) ≫ x = ξ) (M : LieModel G ξ E) :
    LieModel G x (ExtE hx M) where
  pt y := vec y
  tan y := (vec_spec y).1
  inj a b e := val_inj (M.inj (Over.OverMorphism.ext ((vec_spec a).2.trans (by
    rw [show vec a = vec b from e]
    exact (vec_spec b).2.symm))))
  onto v t := by
    obtain ⟨e, he⟩ := M.onto _ (tan_pull g x ξ hx v t)
    have ex : Ext g x M e v := ⟨t, congrArg CommaMorphism.left he⟩
    exact ⟨⟨e, v, ex⟩, (vec_spec (hx := hx) (M := M) ⟨e, v, ex⟩).unique hg ex⟩
  add a b := (vec_spec (a + b)).unique hg ((vec_spec a).mul hx (vec_spec b))
  smul c y := congrArg CommaMorphism.left ((vec_spec (c • y)).unique hg ((vec_spec y).smul c))
end Ext
section Pull
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω'] {ξ : Sp Ω ⟶ X} {ξ' : Sp Ω' ⟶ X'} {f : X' ⟶ X}
  {i : Ω →+* Ω'} {G : Over X} {G' : Over X'} [GrpObj G] [GrpObj G'] {φ : G'.left ⟶ G.left}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω' V']
  {M : LieModel G ξ V} {M' : LieModel G' ξ' V'} {j : V →+ V'}
  {A A' : Type} [CommRing A] [CommRing A'] {g : A →+* Ω} {g' : A' →+* Ω'} {ρ : A →+* A'}
  {x : Sp A ⟶ X} {x' : Sp A' ⟶ X'}
end Pull
end GlobalTheory.CompanionTheory.Ar.LiePull



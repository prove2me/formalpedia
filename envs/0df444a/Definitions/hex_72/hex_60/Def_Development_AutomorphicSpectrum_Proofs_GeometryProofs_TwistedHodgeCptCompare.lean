-- Prove2me | Definitions.hex_72.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptCompare
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptCompare
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:40:36.221454+00:00
-- url     : https://prove2.me/theorems/7260644b-0786-52ea-9c96-1f9ac0c1d040
-- title:
--   Twisted Hodge Cpt Compare
-- statement:
--   Definitions and structural lemmas for Twisted Hodge Cpt Compare, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistedHodgeCptCompare.lean

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_0a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMap
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_a2.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_LieJ_isTanAt_epsOver
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.LieTw
section Rings
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
theorem sp_comp (f : R' →+* R'') (g : R →+* R') : spMap f ≫ spMap g = spMap (f.comp g) := by
  unfold spMap
  rw [← Spec.map_comp]
  rfl
theorem dual_comp_eps (i : R →+* R') (a : R) :
    (dualMap i).comp (epsMul a) = (epsMul (i a)).comp (dualMap i) := by
  ext s <;> simp [dualMap, epsMul, TrivSqZeroExt.algebraMap_eq_inl]
theorem dual_comp_id (i : R →+* R') (j : R' →+* R) (h : ∀ a, j (i a) = a) :
    (dualMap j).comp (dualMap i) = RingHom.id _ := by
  ext s <;> simp [dualMap, h]
theorem sp_eps_dual (i : R →+* R') (a : R) :
    spMap (epsMul (i a)) ≫ spMap (dualMap i) = spMap (dualMap i) ≫ spMap (epsMul a) := by
  rw [sp_comp, sp_comp, dual_comp_eps]
end Rings
section Epi
variable {K L : Type} [Field K] [Field L]
end Epi
section Models
variable {S : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R'] {G : Over S} [GrpObj G]
def castPt {x y : Sp R ⟶ S} {L : Type} [AddCommGroup L] [Module R L] (h : x = y) (M : LieModel G x L) :
    LieModel G y L := h ▸ M
variable (ψ : R' ≃+* R) (x' : Sp R' ⟶ S)
theorem symm_sp : x' = spMap ψ.symm.toRingHom ≫ spMap ψ.toRingHom ≫ x' := by
  rw [← Category.assoc, sp_comp]
  have : ψ.symm.toRingHom.comp ψ.toRingHom = RingHom.id R' := by
    ext a
    simp
  rw [this]
  have hid : spMap (RingHom.id R') = 𝟙 _ := by
    unfold spMap
    rw [CommRingCat.ofHom_id, Spec.map_id]
  rw [hid, Category.id_comp]
def toEps : epsAt x' ⟶ epsAt (spMap ψ.toRingHom ≫ x') :=
  LieJ.epsOver (spMap ψ.toRingHom ≫ x') x' ψ.symm.toRingHom (symm_sp ψ x')
def ofEps : epsAt (spMap ψ.toRingHom ≫ x') ⟶ epsAt x' :=
  LieJ.epsOver x' (spMap ψ.toRingHom ≫ x') ψ.toRingHom rfl
theorem toEps_left : (toEps ψ x').left = spMap (dualMap ψ.symm.toRingHom) := rfl
theorem ofEps_left : (ofEps ψ x').left = spMap (dualMap ψ.toRingHom) := rfl
theorem sp_id_of {A : Type} [CommRing A] {f : A →+* A} (h : f = RingHom.id A) : spMap f = 𝟙 _ := by
  subst h
  unfold spMap
  rw [CommRingCat.ofHom_id, Spec.map_id]
theorem to_of : toEps ψ x' ≫ ofEps ψ x' = 𝟙 _ := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, toEps_left, ofEps_left, sp_comp,
    sp_id_of (dual_comp_id ψ.toRingHom ψ.symm.toRingHom (fun a => by simp))]
  rfl
theorem of_to : ofEps ψ x' ≫ toEps ψ x' = 𝟙 _ := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, toEps_left, ofEps_left, sp_comp,
    sp_id_of (dual_comp_id ψ.symm.toRingHom ψ.toRingHom (fun a => by simp))]
  rfl
def ringModel {L : Type} [AddCommGroup L] [Module R L] [Module R' L] (hL : ∀ (a : R') (e : L), a • e = ψ a • e)
    (M : LieModel G (spMap ψ.toRingHom ≫ x') L) : LieModel G x' L where
  pt e := toEps ψ x' ≫ M.pt e
  tan e := LieJ.isTanAt_epsOver G _ _ _ _ _ (M.tan e)
  inj a b e := M.inj (by
    have h2 : ofEps ψ x' ≫ toEps ψ x' ≫ M.pt a = ofEps ψ x' ≫ toEps ψ x' ≫ M.pt b :=
      congrArg (fun w => ofEps ψ x' ≫ w) e
    rwa [← Category.assoc, ← Category.assoc, of_to, Category.id_comp, Category.id_comp] at h2)
  onto v t := by
    obtain ⟨e, he⟩ := M.onto (ofEps ψ x' ≫ v) (LieJ.isTanAt_epsOver G _ _ _ _ _ t)
    exact ⟨e, by rw [he, ← Category.assoc, to_of, Category.id_comp]⟩
  add a b := by rw [M.add, comp_mul]
  smul c e := by
    rw [hL, Over.comp_left, Over.comp_left, M.smul, toEps_left]
    have h := sp_eps_dual ψ.symm.toRingHom (ψ c)
    have hc : ψ.symm.toRingHom (ψ c) = c := by simp
    rw [hc] at h
    show spMap _ ≫ spMap _ ≫ _ = spMap _ ≫ spMap _ ≫ _
    rw [← Category.assoc, ← h, Category.assoc]
end Models
section Cart
end Cart
section Geo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F}
variable {Y : Model Xo c β} {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type}
  {y : (Σ k, J k) → Ω}
end Geo
end GlobalTheory.CompanionTheory.Ar.LieTw



-- Prove2me | Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T02:15:42.261835+00:00
-- url     : https://prove2.me/theorems/4bb3fc71-ef7e-5078-81e9-eada09c0b6a7
-- title:
--   Exists Is Ob1 Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Is Ob1 Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsOb1NeZero.lean

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Theorems.hex_b1.hex_b1.Thm_GlobalTheory_CechDR_IsPull1_smul
import Theorems.hex_5a.hex_c2.Thm_GlobalTheory_CechDR_IsPull2_smul
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_CechDR_cechDeRhamTotalCocyclesTwo_one
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Obs.Model
section General
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀}
@[nolint unusedArguments] def Idl (_hI : I ^ 2 = 0) (_hs : Function.Surjective π) (_hk : RingHom.ker π = I) : Type := I
variable (hI : I ^ 2 = 0) (hs : Function.Surjective π) (hk : RingHom.ker π = I)
instance : AddCommGroup (Idl hI hs hk) := inferInstanceAs (AddCommGroup I)
instance : Module R (Idl hI hs hk) := inferInstanceAs (Module R I)
instance : SMul R₀ (Idl hI hs hk) := ⟨fun r x ↦ Function.surjInv hs r • x⟩
include hI in
theorem mul_eq_zero_of_mem {a b : R} (ha : a ∈ I) (hb : b ∈ I) : a * b = 0 := by
  have := Ideal.mul_mem_mul ha hb
  rw [← pow_two, hI] at this
  simpa using this
theorem smul_idl (r : R) (x : Idl hI hs hk) : π r • x = r • x := by
  change Function.surjInv hs (π r) • x = r • x
  rw [← sub_eq_zero, ← sub_smul]
  refine Subtype.ext (mul_eq_zero_of_mem hI ?_ x.2)
  rw [← hk, RingHom.mem_ker, map_sub, Function.surjInv_eq hs, sub_self]
instance : Module R₀ (Idl hI hs hk) := hs.moduleLeft π (smul_idl hI hs hk)
instance : Module R₀ᵐᵒᵖ (Idl hI hs hk) := Module.compHom _ ((RingHom.id R₀).fromOpposite mul_comm)
instance : IsCentralScalar R₀ (Idl hI hs hk) := ⟨fun _ _ ↦ rfl⟩
def aug : Aug I π (TrivSqZeroExt R₀ (Idl hI hs hk)) where
  q := TrivSqZeroExt.fstHom R₀ R₀ _
  k := { toFun := fun y ↦ (show I from y.snd).1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  mem y := (show I from y.snd).2
  smul r y := congrArg Subtype.val (smul_idl hI hs hk r y.snd)
  one := rfl
  sq y y' h h' := by
    have h1 : y.fst = 0 := h
    have h2 : y'.fst = 0 := h'
    ext <;> simp [h1, h2]
  inj y h h' := TrivSqZeroExt.ext h (Subtype.ext h')
  surj i hi := ⟨TrivSqZeroExt.inr (show Idl hI hs hk from ⟨i, hi⟩), rfl, rfl⟩
variable {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
variable {C C' : Type} [Category.{0} C] [Category.{0} C'] {F : C ⥤ CommAlgCat.{0} R₀} {F' : C' ⥤ CommAlgCat.{0} R₀}
end General
section Unique
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
def sec (α : Aug I π R₁) : I →+ R₁ := AddMonoidHom.mk' (fun i ↦ (α.surj i.1 i.2).choose) fun i j ↦ by
  have h := fun i : I ↦ (α.surj i.1 i.2).choose_spec
  rw [← sub_eq_zero]
  exact α.inj _ (by simp only [map_sub, map_add, (h _).1]; ring) (by simp only [map_sub, map_add, (h _).2]; simp)
variable {C C' : Type} [Category.{0} C] [Category.{0} C'] {F : C ⥤ CommAlgCat.{0} R₀} {F' : C' ⥤ CommAlgCat.{0} R₀}
end Unique
section Line
open Polynomial
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
variable (hI : I ^ 2 = 0) (hs : Function.Surjective π) (hk : RingHom.ker π = I)
@[reducible] def lineF (R₀ : Type) [CommRing R₀] (C : Type) [Category.{0} C] : C ⥤ CommAlgCat.{0} R₀ where
  obj _ := CommAlgCat.of R₀ R₀[X]
  map _ := CommAlgCat.ofHom (AlgHom.id R₀ R₀[X])
  map_id _ := rfl
  map_comp _ _ := rfl
abbrev sh (i : I) : R[X] →ₐ[R] R[X] := aeval (X + C (i : R))
include hk in
theorem map_sh (i : I) (b : R[X]) : mapRingHom π (sh i b) = mapRingHom π b := by
  have hi : π i = 0 := RingHom.mem_ker.1 (hk ▸ i.2)
  have : (mapRingHom π).comp (sh i : R[X] →+* R[X]) = mapRingHom π := by
    ext <;> simp [hi]
  exact RingHom.congr_fun this b
variable {C : Type} [Category.{0} C]
@[reducible] def shPre (c : ∀ T T' : C, (T ⟶ T') → I) : Pre I π (lineF R₀ C) where
  B _ := CommAlgCat.of R R[X]
  p _ := mapRingHom π
  semi _ r b := by simp [smul_eq_C_mul]
  surj _ := Polynomial.map_surjective π hs
  ker _ b := by
    rw [← RingHom.mem_ker, Polynomial.ker_mapRingHom, hk]; rfl
  smooth _ := (⟨inferInstance, inferInstance⟩ : Algebra.Smooth R R[X])
  ρ a := sh (c _ _ a)
  nat a b := map_sh hk _ b
def th (α : Aug I π R₁) (σ : R₁ ⊗[R₀] R₀[X] →+ R[X]) (i : I) : Ω[R₀[X]⁄R₀] →+ R[X] :=
  AddMonoidHom.mk' (fun w ↦ σ (sec α i ⊗ₜ polynomialEquiv R₀ w)) fun _ _ ↦ by
    rw [map_add, TensorProduct.tmul_add, map_add]
def dX (R₀ : Type) [CommRing R₀] (C : Type) [Category.{0} C] : Glob1 (lineF R₀ C) :=
  ⟨fun _ ↦ D R₀ R₀[X] X, fun _ _ a ↦ by
    first | exact p1_D (lineF R₀ C) a X | exact (p1_D (lineF R₀ C) a X).symm⟩
end Line
end GlobalTheory.Obs.Model



-- Prove2me | Definitions.hex_84.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Scalars
-- name    : GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Scalars
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T10:22:53.807542+00:00
-- url     : https://prove2.me/theorems/84220d39-ac78-534a-8a8e-d9c49cdef34c
-- title:
--   Scalars
-- statement:
--   Definitions and structural lemmas for Scalars, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/Scalars.lean

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_5a.hex_05.Thm_GroundTheory_ProfCoh_isOpen_stabilizer
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory groupCohomology
universe u
section Bridge
variable {k k' G : Type u} [CommRing k] [CommRing k'] [Group G] [TopologicalSpace G]
def cochainsAddEquiv {A : Rep.{u} k G} {A' : Rep.{u} k' G} (e : A ≃+ A') (n : ℕ) :
    locallyConstantCochains A n ≃+ locallyConstantCochains A' n where
  toFun x := ⟨fun g => e (x.1 g), x.2.comp e⟩
  invFun x := ⟨fun g => e.symm (x.1 g), x.2.comp e.symm⟩
  left_inv _ := Subtype.ext (funext fun _ => e.symm_apply_apply _)
  right_inv _ := Subtype.ext (funext fun _ => e.apply_symm_apply _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add e _ _)
@[simp]
theorem cochainsAddEquiv_apply {A : Rep.{u} k G} {A' : Rep.{u} k' G} (e : A ≃+ A') (n : ℕ)
    (x : locallyConstantCochains A n) (g : Fin n → G) :
    (cochainsAddEquiv e n x : (Fin n → G) → A') g = e ((x : (Fin n → G) → A) g) :=
  rfl
variable [IsTopologicalGroup G] {A : Rep.{u} k G} {A' : Rep.{u} k' G} [IsDiscreteRep A]
  [IsDiscreteRep A'] (e : A ≃+ A') (he : ∀ (g : G) (a : A), e (A.ρ g a) = A'.ρ g (e a))
omit [TopologicalSpace G] [IsTopologicalGroup G] [IsDiscreteRep A] [IsDiscreteRep A'] in
include he in

theorem addEquiv_inhomogeneousCochains_d (i : ℕ) (f : (Fin i → G) → A) (g : Fin (i + 1) → G) :
    e ((inhomogeneousCochains.d A i).hom f g) =
      (inhomogeneousCochains.d A' i).hom (fun h => e (f h)) g := by
  rw [inhomogeneousCochains.d_hom_apply, inhomogeneousCochains.d_hom_apply, map_add, map_sum, he]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  have hk : ∀ (c : ℕ) (a : A), ((-1 : k) ^ c) • a = ((-1 : ℤ) ^ c) • a := fun c a => by
    rw [← Int.cast_smul_eq_zsmul k]
    push_cast
    rfl
  have hk' : ∀ (c : ℕ) (a : A'), ((-1 : k') ^ c) • a = ((-1 : ℤ) ^ c) • a := fun c a => by
    rw [← Int.cast_smul_eq_zsmul k']
    push_cast
    rfl
  rw [hk, hk', map_zsmul]
include he in

theorem cochainsAddEquiv_d (i j : ℕ) (x : (cochainsComplex A).X i) :
    cochainsAddEquiv e j (((cochainsComplex A).d i j).hom x) =
      ((cochainsComplex A').d i j).hom (cochainsAddEquiv e i x) := by
  rcases eq_or_ne (i + 1) j with rfl | hij
  · rw [cochainsComplex_d, cochainsComplex_d]
    apply Subtype.ext
    funext g
    exact addEquiv_inhomogeneousCochains_d e he i x.1 g
  · have h' : ¬ (ComplexShape.up ℕ).Rel i j := hij
    rw [HomologicalComplex.shape _ _ _ h', HomologicalComplex.shape _ _ _ h']
    exact map_zero _
noncomputable def cochainsAbIso (i : ℕ) :
    (forget₂ (ModuleCat.{u} k) Ab).obj ((cochainsComplex A).X i) ≅
      (forget₂ (ModuleCat.{u} k') Ab).obj ((cochainsComplex A').X i) :=
  (cochainsAddEquiv e i).toAddCommGrpIso
noncomputable def cochainsScAbIso (n : ℕ) :
    (forget₂ (ModuleCat.{u} k) Ab).mapShortComplex.obj ((cochainsComplex A).sc n) ≅
      (forget₂ (ModuleCat.{u} k') Ab).mapShortComplex.obj ((cochainsComplex A').sc n) :=
  ShortComplex.isoMk (cochainsAbIso e _) (cochainsAbIso e _) (cochainsAbIso e _)
    (by
      ext x
      exact (cochainsAddEquiv_d e he _ _ x).symm)
    (by
      ext x
      exact (cochainsAddEquiv_d e he _ _ x).symm)
end Bridge
section HomologyAb
variable {k k' : Type u} [CommRing k] [CommRing k']
noncomputable def homologyAbIsoOfAbIso {S₁ : ShortComplex (ModuleCat.{u} k)}
    {S₂ : ShortComplex (ModuleCat.{u} k')}
    (σ : (forget₂ (ModuleCat.{u} k) Ab).mapShortComplex.obj S₁ ≅
      (forget₂ (ModuleCat.{u} k') Ab).mapShortComplex.obj S₂) :
    (ShortComplex.homologyFunctor _ ⋙ forget₂ (ModuleCat.{u} k) Ab).obj S₁ ≅
      (ShortComplex.homologyFunctor _ ⋙ forget₂ (ModuleCat.{u} k') Ab).obj S₂ :=
  ((ShortComplex.homologyFunctorIso (forget₂ (ModuleCat.{u} k) Ab)).app S₁).symm ≪≫
    (ShortComplex.homologyFunctor Ab).mapIso σ ≪≫
    (ShortComplex.homologyFunctorIso (forget₂ (ModuleCat.{u} k') Ab)).app S₂
end HomologyAb
section Cohomology
variable {k k' G : Type u} [CommRing k] [CommRing k'] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {A : Rep.{u} k G} {A' : Rep.{u} k' G} [IsDiscreteRep A]
  [IsDiscreteRep A'] (e : A ≃+ A') (he : ∀ (g : G) (a : A), e (A.ρ g a) = A'.ρ g (e a))
noncomputable def cohomologyAddEquivOfEquiv (n : ℕ) : cohomology A n ≃+ cohomology A' n :=
  (homologyAbIsoOfAbIso (cochainsScAbIso e he n)).addCommGroupIsoToAddEquiv
end Cohomology
section ZMod
variable {G : Type} [Group G] (l : ℕ) (A : Rep.{0} (ULift.{0} ℤ) G)
  (hA : ∀ a : A, l • a = 0)
noncomputable def zmodRepOfTorsion : Rep.{0} (ZMod l) G :=
  letI : Module (ZMod l) A := AddCommGroup.zmodModule hA
  Rep.of (X := A)
    { toFun := fun g => (A.ρ g).toAddMonoidHom.toZModLinearMap l
      map_one' := by
        ext a
        simp
      map_mul' := fun g h => by
        ext a
        simp [Module.End.mul_apply] }
def zmodRepOfTorsionEquiv : A ≃+ zmodRepOfTorsion l A hA :=
  AddEquiv.refl A
variable [TopologicalSpace G]
instance isDiscreteRep_zmodRepOfTorsion [IsDiscreteRep A] :
    IsDiscreteRep (zmodRepOfTorsion l A hA) :=
  ⟨fun a => isOpen_stabilizer A a⟩
variable [IsTopologicalGroup G] [IsDiscreteRep A]
noncomputable def cohomologyZModEquiv (n : ℕ) :
    cohomology A n ≃+ cohomology (zmodRepOfTorsion l A hA) n :=
  cohomologyAddEquivOfEquiv (zmodRepOfTorsionEquiv l A hA) (fun _ _ => rfl) n
end ZMod
end GroundTheory.ProfCoh



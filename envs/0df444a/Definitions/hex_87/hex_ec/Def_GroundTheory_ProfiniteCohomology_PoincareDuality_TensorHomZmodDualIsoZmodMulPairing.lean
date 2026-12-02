-- Prove2me | Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
-- name    : GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T11:00:44.020273+00:00
-- url     : https://prove2.me/theorems/87ec498a-1d1d-57ce-ad8a-a82b6d9b7187
-- title:
--   Tensor Hom Zmod Dual Iso Zmod Mul Pairing
-- statement:
--   Definitions and structural lemmas for Tensor Hom Zmod Dual Iso Zmod Mul Pairing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/TensorHomZmodDualIsoZmodMulPairing.lean

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_df.hex_ab.Thm_GroundTheory_ProfCoh_QZDual_addCharEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_7e.hex_b3.Thm_GroundTheory_ProfCoh_QZ_addCharEquiv_apply
import Theorems.hex_43.hex_1d.Thm_GroundTheory_ProfCoh_QZ_evalHom_apply
import Theorems.hex_ec.hex_7b.Thm_GroundTheory_ProfCoh_cartierDualZModIso_hom
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_90.hex_6d.Thm_GroundTheory_ProfCoh_dualMap_comp
import Theorems.hex_a4.hex_50.Thm_GroundTheory_ProfCoh_invariantsTensorHom_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_ea.hex_82.Thm_GroundTheory_ProfCoh_pairingHom_tmul
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
import Theorems.hex_24.hex_ab.Thm_GroundTheory_ProfCoh_toCartierDualCartierDual_hom_apply
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_24.hex_c1.Thm_GroundTheory_ProfCoh_zmodMulPairing_tmul
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZ.addCharEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZ.evalHom_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.addCharEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cartierDualZModIso_hom
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.invariantsTensorHom_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.pairingHom_tmul
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom
attribute [local simp] GroundTheory.ProfCoh.toCartierDualCartierDual_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.zmodMulPairing_tmul
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
abbrev zmodULiftModule (n : ℕ) : Module (ULift.{u} ℤ) (ULift.{u} (ZMod n)) :=
  (zmodRep.{u} PUnit.{u + 1} n).hV2
attribute [local instance 3000] zmodULiftModule
variable {G : Type u} [Group G] {n : ℕ}
section Basic
variable {D M : Rep.{u} (ULift.{u} ℤ) G}
instance finite_dualRep [Finite D] [Finite M] : Finite (dualRep D M) :=
  Finite.of_injective (fun f : M →ₗ[ULift.{u} ℤ] D => (f : M → D)) DFunLike.coe_injective
end Basic
section EvalAt
variable {k : Type u} [CommRing k]
theorem dualMap_zero (D : Rep.{u} k G) {A B : Rep.{u} k G} : dualMap D (0 : A ⟶ B) = 0 := by
  ext f a
  change f ((0 : A ⟶ B).hom a) = 0
  rw [Rep.zero_hom]
  exact map_zero f
def dualEvalAt (D X : Rep.{u} k G) (x : X) (hx : ∀ g : G, X.ρ g x = x) : dualRep D X ⟶ D :=
  Rep.ofHom ⟨{ toFun := fun ν => (ν : X →ₗ[k] D) x
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }, fun σ => LinearMap.ext fun ν => by
    change D.ρ σ ((ν : X →ₗ[k] D) (X.ρ σ⁻¹ x)) = D.ρ σ ((ν : X →ₗ[k] D) x)
    rw [hx]⟩
end EvalAt
section Exact
attribute [local instance 3000] Submodule.Quotient.module
variable (D : Rep.{u} (ULift.{u} ℤ) G)
abbrev dualShortComplex (S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)) :
    ShortComplex (Rep.{u} (ULift.{u} ℤ) G) :=
  ShortComplex.mk (dualMap D S.g) (dualMap D S.f) (by
    rw [← dualMap_comp, S.zero, dualMap_zero])
variable {D}
end Exact
section ZModDual
variable (n) (D : Rep.{u} (ULift.{u} ℤ) G) (hD : ∀ d : D, n • d = 0)
def zmodDualHom : dualRep D (zmodRep.{u} G n) ⟶ D :=
  dualEvalAt D (zmodRep.{u} G n) (ULift.up 1) fun _ => rfl
theorem zmodDualHom_hom_apply (ν : dualRep D (zmodRep.{u} G n)) :
    (zmodDualHom n D).hom ν = ν (ULift.up 1 : zmodRep.{u} G n) :=
  rfl
theorem dualRep_zmodRep_apply (ν : dualRep D (zmodRep.{u} G n)) (a : ZMod n) :
    ν (ULift.up a : zmodRep.{u} G n) = (ZMod.cast a : ℤ) • ν (ULift.up 1 : zmodRep.{u} G n) := by
  conv_lhs => rw [← ZMod.intCast_zmod_cast a]
  rw [zmodRep_eq_zsmul G n, map_zsmul]
include hD in
theorem bijective_zmodDualHom : Function.Bijective (zmodDualHom n D).hom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro ν hν
    rw [zmodDualHom_hom_apply] at hν
    refine DFunLike.ext _ _ fun a => ?_
    obtain ⟨a⟩ := a
    rw [dualRep_zmodRep_apply, hν, zsmul_zero]
    rfl
  · intro d
    refine ⟨(uliftIntLinearEquivAddHom (zmodRep.{u} G n) D).symm
      ((zmodMulAddHom n hD).flip d |>.comp
        ((AddEquiv.ulift : ULift.{u} (ZMod n) ≃+ ZMod n).toAddMonoidHom.comp
          (AddMonoidHom.id (zmodRep.{u} G n)))), ?_⟩
    change (zmodMulAddHom n hD) 1 d = d
    rw [zmodMulAddHom_apply]
    rw [zsmul_eq_zsmul_of_intCast_eq hD (b := 1) (by simp) d, one_zsmul]
def zmodDualIso : dualRep D (zmodRep.{u} G n) ≅ D :=
  Rep.isoOfBijective (zmodDualHom n D) (bijective_zmodDualHom n D hD)
end ZModDual
end GroundTheory.ProfCoh



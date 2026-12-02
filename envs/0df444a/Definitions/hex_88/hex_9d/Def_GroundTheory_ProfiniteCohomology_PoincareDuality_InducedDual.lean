-- Prove2me | Definitions.hex_88.hex_9d.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_InducedDual
-- name    : GroundTheory_ProfiniteCohomology_PoincareDuality_InducedDual
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T11:16:34.86192+00:00
-- url     : https://prove2.me/theorems/889d6f21-8926-5bf5-beda-8374cc5302c1
-- title:
--   Induced Dual
-- statement:
--   Definitions and structural lemmas for Induced Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/InducedDual.lean

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_ec.hex_7b.Thm_GroundTheory_ProfCoh_cartierDualZModIso_hom
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_0a.hex_8e.Thm_GroundTheory_ProfCoh_coindTrace_hom_apply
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
section Module
variable {k Γ : Type u} [CommRing k] [Group Γ] (W : Subgroup Γ) (V : Type u) [AddCommGroup V]
  [Module k V]
theorem coind_trivial_apply_mul (f : Rep.coind W.subtype (Rep.trivial k W V)) (w : W) (x : Γ) :
    f.1 ((w : Γ) * x) = f.1 x :=
  f.2 w x
def coindSingleFun (a : V) : Rep.coind W.subtype (Rep.trivial k W V) :=
  ⟨(W : Set Γ).indicator fun _ => a, fun w x => by
    change (W : Set Γ).indicator (fun _ => a) ((w : Γ) * x) = (W : Set Γ).indicator (fun _ => a) x
    by_cases hx : x ∈ W
    · rw [Set.indicator_of_mem (W.mul_mem w.2 hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem]
      exact fun h => hx ((Subgroup.mul_mem_cancel_left W w.2).1 h)⟩
def coindSingle : Rep.trivial k W V ⟶ Rep.res W.subtype (Rep.coind W.subtype (Rep.trivial k W V)) :=
  Rep.ofHom ⟨{ toFun := coindSingleFun W V
               map_add' := fun a b => Subtype.ext (funext fun x => by
                 change (W : Set Γ).indicator (fun _ => a + b) x =
                   (W : Set Γ).indicator (fun _ => a) x + (W : Set Γ).indicator (fun _ => b) x
                 by_cases hx : x ∈ W <;> simp [hx])
               map_smul' := fun c a => Subtype.ext (funext fun x => by
                 change (W : Set Γ).indicator (fun _ => c • a) x =
                   c • (W : Set Γ).indicator (fun _ => a) x
                 by_cases hx : x ∈ W <;> simp [hx]) }, fun w => by
    refine LinearMap.ext fun a => Subtype.ext (funext fun x => ?_)
    change (W : Set Γ).indicator (fun _ => a) x = (W : Set Γ).indicator (fun _ => a) (x * w)
    by_cases hx : x ∈ W
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (W.mul_mem hx w.2)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem]
      exact fun h => hx ((Subgroup.mul_mem_cancel_right W w.2).1 h)⟩
variable (D : Rep.{u} k Γ)
def coindDualPairingFun (f : Rep.coind W.subtype (Rep.trivial k W V))
    (μ : Rep.coind W.subtype (dualRep (Rep.res W.subtype D) (Rep.trivial k W V))) :
    Rep.coind W.subtype (Rep.res W.subtype D) :=
  ⟨fun x => (μ.1 x : V →ₗ[k] D) (f.1 x), fun w x => by
    have hμ : μ.1 ((w : Γ) * x) = _ := μ.2 w x
    have hf : f.1 ((w : Γ) * x) = _ := f.2 w x
    change (μ.1 ((w : Γ) * x) : V →ₗ[k] D) (f.1 ((w : Γ) * x)) =
      D.ρ (w : Γ) ((μ.1 x : V →ₗ[k] D) (f.1 x))
    rw [hμ, hf]
    rfl⟩
def coindDualPairing :
    Rep.coind W.subtype (Rep.trivial k W V) ⊗
        Rep.coind W.subtype (dualRep (Rep.res W.subtype D) (Rep.trivial k W V)) ⟶
      Rep.coind W.subtype (Rep.res W.subtype D) :=
  pairingHom (LinearMap.mk₂ k (coindDualPairingFun W V D)
      (fun _ _ μ => Subtype.ext (funext fun x => (μ.1 x : V →ₗ[k] D).map_add _ _))
      (fun _ _ μ => Subtype.ext (funext fun x => (μ.1 x : V →ₗ[k] D).map_smul _ _))
      (fun _ _ _ => Subtype.ext (funext fun _ => rfl))
      (fun _ _ _ => Subtype.ext (funext fun _ => rfl)))
    fun _ _ _ => Subtype.ext (funext fun _ => rfl)
def coindDualRestrict :
    Rep.res W.subtype (dualRep D (Rep.coind W.subtype (Rep.trivial k W V))) ⟶
      dualRep (Rep.res W.subtype D) (Rep.trivial k W V) :=
  Rep.ofHom ⟨{ toFun := fun l => (l : Rep.coind W.subtype (Rep.trivial k W V) →ₗ[k] D) ∘ₗ
                  (coindSingle (k := k) W V).hom.toLinearMap
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }, fun w => by
    refine LinearMap.ext fun l => LinearMap.ext fun a => ?_
    change D.ρ (w : Γ) (l ((Rep.coind W.subtype (Rep.trivial k W V)).ρ (w : Γ)⁻¹
        ((coindSingle (k := k) W V).hom a))) =
      D.ρ (w : Γ) (l ((coindSingle (k := k) W V).hom ((Rep.trivial k W V).ρ w⁻¹ a)))
    rw [Rep.hom_comm_apply]
    rfl⟩
def coindDualInv :
    dualRep D (Rep.coind W.subtype (Rep.trivial k W V)) ⟶
      Rep.coind W.subtype (dualRep (Rep.res W.subtype D) (Rep.trivial k W V)) :=
  Rep.resCoindToHom W.subtype _ _ (coindDualRestrict W V D)
section Sum
variable [W.FiniteIndex]
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex
theorem sum_ite_mul_out_mem {M : Type*} [AddCommMonoid M] (F : Γ → M)
    (hF : ∀ (x : Γ) (w : W), F (x * w) = F x) (h : Γ) :
    ∑ c : Γ ⧸ W, (by classical exact if h * c.out ∈ W then F c.out else 0) = F h⁻¹ := by
  classical
  rw [Finset.sum_eq_single ((h⁻¹ : Γ) : Γ ⧸ W)]
  · obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul W h⁻¹
    have hmem : h * (((h⁻¹ : Γ) : Γ ⧸ W).out) ∈ W := by
      rw [hw, ← mul_assoc, mul_inv_cancel, one_mul]
      exact w.2
    change (if h * (((h⁻¹ : Γ) : Γ ⧸ W).out) ∈ W then F (((h⁻¹ : Γ) : Γ ⧸ W).out) else 0) = _
    rw [if_pos hmem, hw, hF]
  · intro c _ hc
    rw [if_neg]
    intro hmem
    apply hc
    rw [← QuotientGroup.out_eq' c]
    refine QuotientGroup.eq.2 ?_
    have := W.inv_mem hmem
    rwa [mul_inv_rev] at this
  · intro h'
    exact absurd (Finset.mem_univ _) h'
theorem sum_coindSingle (f : Rep.coind W.subtype (Rep.trivial k W V)) :
    ∑ c : Γ ⧸ W, (Rep.coind W.subtype (Rep.trivial k W V)).ρ c.out
      ((coindSingle (k := k) W V).hom (f.1 c.out⁻¹)) = f := by
  classical
  refine Subtype.ext (funext fun h => ?_)
  rw [Submodule.coe_sum, Finset.sum_apply]
  have key := sum_ite_mul_out_mem W (fun x => f.1 x⁻¹) (fun x w => by
    rw [mul_inv_rev]
    exact coind_trivial_apply_mul W V f w⁻¹ x⁻¹) h
  rw [inv_inv] at key
  rw [← key]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (W : Set Γ).indicator (fun _ => f.1 c.out⁻¹) (h * c.out) = _
  rw [Set.indicator_apply]
  rfl
def coindDualHom :
    Rep.coind W.subtype (dualRep (Rep.res W.subtype D) (Rep.trivial k W V)) ⟶
      dualRep D (Rep.coind W.subtype (Rep.trivial k W V)) :=
  Rep.tensorHomEquiv _ _ _ (coindDualPairing W V D ≫ coindTrace W D)
theorem coindDualInv_comp_coindDualHom :
    coindDualInv W V D ≫ coindDualHom W V D = 𝟙 _ := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun l => ?_))
  refine LinearMap.ext fun f => ?_
  change (coindTrace W D).hom ((coindDualPairing W V D).hom (f ⊗ₜ[k] (coindDualInv W V D).hom l)) =
    (l : Rep.coind W.subtype (Rep.trivial k W V) →ₗ[k] D) f
  rw [coindTrace_hom_apply]
  conv_rhs => rw [← sum_coindSingle W V f, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change D.ρ c.out (D.ρ c.out⁻¹ (l ((Rep.coind W.subtype (Rep.trivial k W V)).ρ c.out⁻¹⁻¹
    ((coindSingle (k := k) W V).hom (f.1 c.out⁻¹))))) = _
  rw [inv_inv, Representation.self_inv_apply]
theorem coindDualHom_comp_coindDualInv :
    coindDualHom W V D ≫ coindDualInv W V D = 𝟙 _ := by
  classical
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun μ => ?_))
  refine Subtype.ext (funext fun h => ?_)
  change (((coindDualInv W V D).hom ((coindDualHom W V D).hom μ)).1 h : V →ₗ[k] D) =
    (μ.1 h : V →ₗ[k] D)
  refine LinearMap.ext fun a => ?_
  change D.ρ h ((coindTrace W D).hom ((coindDualPairing W V D).hom
    ((Rep.coind W.subtype (Rep.trivial k W V)).ρ h⁻¹ ((coindSingle (k := k) W V).hom a) ⊗ₜ[k] μ))) =
      (μ.1 h : V →ₗ[k] D) a
  rw [coindTrace_hom_apply, map_sum]
  have key := sum_ite_mul_out_mem W (fun x => D.ρ h (D.ρ x ((μ.1 x⁻¹ : V →ₗ[k] D) a)))
    (fun x w => by
      have hμ : μ.1 ((w⁻¹ : W) * x⁻¹) = _ := μ.2 w⁻¹ x⁻¹
      change D.ρ h (D.ρ (x * w) ((μ.1 (x * w)⁻¹ : V →ₗ[k] D) a)) = _
      rw [mul_inv_rev]
      change D.ρ h (D.ρ (x * w) ((μ.1 ((w⁻¹ : W) * x⁻¹) : V →ₗ[k] D) a)) = _
      rw [hμ]
      change D.ρ h (D.ρ (x * w) (D.ρ ((w⁻¹ : W) : Γ) ((μ.1 x⁻¹ : V →ₗ[k] D)
        ((Rep.trivial k W V).ρ (w⁻¹)⁻¹ a)))) = _
      rw [map_mul, Module.End.mul_apply]
      congr 2
      change D.ρ (w : Γ) (D.ρ (w : Γ)⁻¹ _) = _
      rw [Representation.self_inv_apply]
      rfl) h
  rw [inv_inv, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply] at key
  rw [← key]
  refine Finset.sum_congr rfl fun c _ => ?_
  change D.ρ h (D.ρ c.out ((μ.1 c.out⁻¹ : V →ₗ[k] D)
    ((W : Set Γ).indicator (fun _ => a) (c.out⁻¹ * h⁻¹)))) = _
  by_cases hc : h * c.out ∈ W
  · rw [if_pos hc, Set.indicator_of_mem]
    rw [← mul_inv_rev]
    exact W.inv_mem hc
  · rw [if_neg hc, Set.indicator_of_notMem, map_zero, map_zero, map_zero]
    intro hmem
    apply hc
    have := W.inv_mem hmem
    rwa [mul_inv_rev, inv_inv, inv_inv] at this
def coindDualIso :
    Rep.coind W.subtype (dualRep (Rep.res W.subtype D) (Rep.trivial k W V)) ≅
      dualRep D (Rep.coind W.subtype (Rep.trivial k W V)) where
  hom := coindDualHom W V D
  inv := coindDualInv W V D
  hom_inv_id := coindDualHom_comp_coindDualInv W V D
  inv_hom_id := coindDualInv_comp_coindDualHom W V D
end Sum
end Module
end GroundTheory.ProfCoh



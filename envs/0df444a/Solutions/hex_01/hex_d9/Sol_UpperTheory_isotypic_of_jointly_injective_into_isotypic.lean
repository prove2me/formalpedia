-- Prove2me | solution 1 for UpperTheory.isotypic_of_jointly_injective_into_isotypic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:06:20.84663+00:00
-- url     : https://prove2.me/submissions/2d5ce449-e43d-4c12-9055-c911767aaa4f

import Mathlib
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_6c.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsotypicOfJointlyInjectiveIntoIsotypic
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_48.hex_71.Thm_GlobalTheory_CuspRep_LocUniq_equiv_of_iSup_range
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


section
open GlobalTheory.CuspRep
private theorem iSup_range_of_jointly_injective {R M S N I : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup S] [Module R S] [AddCommGroup N] [Module R N] [IsSimpleModule R S] [Finite I]
    (h : ∀ x : M, x ∈ ⨆ f : S →ₗ[R] M, LinearMap.range f) (j : I → N →ₗ[R] M)
    (hj : ∀ y, (∀ i, j i y = 0) → y = 0) (y : N) : y ∈ ⨆ f : S →ₗ[R] N, LinearMap.range f := by
  have hM : IsSemisimpleModule R M := by
    refine IsSemisimpleModule.of_sSup_simples_eq_top (top_le_iff.1 fun x _ => ?_)
    refine (iSup_le (a := sSup {m : Submodule R M | IsSimpleModule R m}) fun f => ?_) (h x)
    rcases LinearMap.injective_or_eq_zero f with hf | rfl
    · exact le_sSup (IsSimpleModule.congr (LinearEquiv.ofInjective f hf).symm)
    · simp
  have hinj : Function.Injective (LinearMap.pi j) := by
    rw [injective_iff_map_eq_zero]
    exact fun z hz => hj z fun i => congrFun hz i
  have hN : IsSemisimpleModule R N := IsSemisimpleModule.congr (LinearEquiv.ofInjective _ hinj)
  have hy : y ∈ sSup {m : Submodule R N | IsSimpleModule R m} := by
    rw [IsSemisimpleModule.sSup_simples_eq_top]; trivial
  refine (sSup_le (a := ⨆ f : S →ₗ[R] N, LinearMap.range f) fun m hm => ?_) hy
  have hm' : IsSimpleModule R m := hm
  by_cases hz : ∀ i, (j i).comp m.subtype = 0
  · intro z hzm
    have : z = 0 := hj z fun i => LinearMap.congr_fun (hz i) ⟨z, hzm⟩
    rw [this]; exact zero_mem _
  · obtain ⟨i, hi⟩ := not_forall.1 hz
    have hi' := (LinearMap.injective_or_eq_zero ((j i).comp m.subtype)).resolve_right hi
    obtain ⟨e⟩ := LocUniq.equiv_of_iSup_range h _ hi'
    intro z hzm
    exact Submodule.mem_iSup_of_mem (m.subtype.comp e.toLinearMap) ⟨e.symm ⟨z, hzm⟩, by simp⟩
end

set_option autoImplicit false
open GlobalTheory.CuspRep
namespace UpperTheory
theorem _root_.solution :
    ∀ (Γ X V : Type) [Group Γ] [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ Γ X) (τ : Representation ℂ Γ V), σ.IsIrreducible → (⨆ f : {f : X →ₗ[ℂ] V // ∀ g v, f (σ g v) = τ g (f v)}, LinearMap.range f.1) = ⊤ → ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ Γ Y) (I : Type) [Finite I] (j : I → Y →ₗ[ℂ] V), (∀ i g y, j i (ρ g y) = τ g (j i y)) → (∀ y, (∀ i, j i y = 0) → y = 0) → (⨆ f : {f : X →ₗ[ℂ] Y // ∀ g v, f (σ g v) = ρ g (f v)}, LinearMap.range f.1) = ⊤ := by
  intro Γ X V _ _ _ _ _ σ τ hσ h Y _ _ ρ I _ j hj hj0
  have key := iSup_range_of_jointly_injective (R := MonoidAlgebra ℂ Γ) (S := σ.asModule) (M := τ.asModule)
    (N := ρ.asModule) (fun x => by
      have hx : τ.asModuleEquiv x ∈ (⨆ f : {f : X →ₗ[ℂ] V // ∀ g v, f (σ g v) = τ g (f v)},
        LinearMap.range f.1) := h ▸ Submodule.mem_top
      have hle : (⨆ f : {f : X →ₗ[ℂ] V // ∀ g v, f (σ g v) = τ g (f v)},
          LinearMap.range f.1) ≤ ((⨆ f : σ.asModule →ₗ[MonoidAlgebra ℂ Γ] τ.asModule,
          LinearMap.range f).restrictScalars ℂ).comap τ.asModuleEquiv.symm.toLinearMap := by
        refine iSup_le fun f => ?_
        rintro _ ⟨v, rfl⟩
        let f' : σ.IntertwiningMap τ := ⟨f.1, fun g => LinearMap.ext (f.2 g)⟩
        have : Representation.IntertwiningMap.equivLinearMapAsModule σ τ f' (σ.asModuleEquiv.symm v) ∈
            ⨆ f : σ.asModule →ₗ[MonoidAlgebra ℂ Γ] τ.asModule, LinearMap.range f :=
          Submodule.mem_iSup_of_mem (Representation.IntertwiningMap.equivLinearMapAsModule σ τ f') ⟨_, rfl⟩
        exact this
      exact hle hx)
    (fun i => Representation.IntertwiningMap.equivLinearMapAsModule ρ τ ⟨j i, fun g => LinearMap.ext (hj i g)⟩)
    (fun y hy => hj0 y hy)
  refine top_le_iff.1 fun y _ => ?_
  refine Submodule.iSup_induction _ (motive := fun z : ρ.asModule => ρ.asModuleEquiv z ∈
    (⨆ f : {f : X →ₗ[ℂ] Y // ∀ g v, f (σ g v) = ρ g (f v)}, LinearMap.range f.1))
    (key (ρ.asModuleEquiv.symm y)) ?_ ?_ ?_
  · rintro f _ ⟨v, rfl⟩
    let f' := (Representation.IntertwiningMap.equivLinearMapAsModule σ ρ).symm f
    exact Submodule.mem_iSup_of_mem ⟨f'.toLinearMap, fun g v => LinearMap.congr_fun (f'.isIntertwining' g) v⟩
      ⟨σ.asModuleEquiv v, rfl⟩
  · rw [map_zero]; exact zero_mem _
  · intro a b ha hb
    rw [map_add]; exact add_mem ha hb
end UpperTheory

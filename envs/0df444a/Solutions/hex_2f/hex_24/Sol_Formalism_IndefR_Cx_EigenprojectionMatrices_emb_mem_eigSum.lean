-- Prove2me | solution 1 for Formalism.IndefR.Cx.EigenprojectionMatrices.emb_mem_eigSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:31:01.456172+00:00
-- url     : https://prove2.me/submissions/a51b544f-2b3e-4b00-a554-6a1040ef182d

import Mathlib
import Definitions.hex_a0.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutE
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
import Theorems.hex_2e.hex_38.Thm_P2M_Formalism_IndefR_Cx_EigenprojectionMatrices_toLin__sub_pow_31b870d3965b
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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



set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting
open Formalism.IndefR.Cx.EigenprojectionMatrices
variable {K : Type} [Field K] {I : Type} {N' : ℕ}
namespace Formalism.IndefR.Cx.EigenprojectionMatrices
theorem _root_.solution (σ : K →+* ℂ) (M : I → Matrix (Fin N') (Fin N') K) (C : (I → K) → Prop) {u : Fin N' → K}
    (hu : u ∈ Col.eigSum (fun i => Matrix.toLin' (M i)) C) :
    (fun a => σ (u a)) ∈ Col.eigSum (linF fun i => (M i).map σ) (fun y => ∃ x, C x ∧ y = fun i => σ (x i)) := by
  have hM : ∀ (i : I) (c : K) (m : ℕ) (v : Fin N' → K),
      (fun a => σ ((((M i - c • 1) ^ m) *ᵥ v) a)) = (((M i).map σ - σ c • 1) ^ m) *ᵥ (fun a => σ (v a)) := by
    intro i c m v
    have hX : ((M i - c • 1) ^ m).map σ = ((M i).map σ - σ c • 1) ^ m := by
      rw [← RingHom.mapMatrix_apply, map_pow, map_sub, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
      congr 2
      ext p q
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    funext a
    rw [RingHom.map_mulVec, hX]
    rfl
  have hat : ∀ x, ∀ v ∈ Col.eigAt (fun i => Matrix.toLin' (M i)) x,
      (fun a => σ (v a)) ∈ Col.eigAt (linF fun i => (M i).map σ) (fun i => σ (x i)) := by
    intro x v hv
    simp only [Col.eigAt, Submodule.mem_iInf] at hv ⊢
    intro i
    obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (hv i)
    refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨m, ?_⟩
    rw [toLin'_sub_pow] at hm
    have e := toLin'_sub_pow ((M i).map σ) (σ (x i)) m (fun a => σ (v a))
    simp only [linF]
    rw [e, ← hM i (x i) m v, hm]
    funext a
    simp
  let g : (Fin N' → K) →ₛₗ[σ] (Fin N' → ℂ) :=
    { toFun := fun v a => σ (v a)
      map_add' := fun v w => by funext a; simp
      map_smul' := fun c v => by funext a; simp }
  have hle : Col.eigSum (fun i => Matrix.toLin' (M i)) C ≤ (Col.eigSum (linF fun i => (M i).map σ)
      (fun y => ∃ x, C x ∧ y = fun i => σ (x i))).comap g := by
    unfold Col.eigSum
    refine iSup₂_le fun x hx => ?_
    intro v hv
    have h1 : Col.eigAt (linF fun i => (M i).map σ) (fun i => σ (x i)) ≤
        ⨆ (y) (_ : ∃ x, C x ∧ y = fun i => σ (x i)), Col.eigAt (linF fun i => (M i).map σ) y :=
      le_iSup₂_of_le (fun i => σ (x i)) ⟨x, hx, rfl⟩ le_rfl
    exact h1 (hat x v hv)
  exact hle hu
end Formalism.IndefR.Cx.EigenprojectionMatrices

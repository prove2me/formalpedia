-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.J2at_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:09:42.031055+00:00
-- url     : https://prove2.me/submissions/68873c8e-47e1-4ace-a209-34b68d672476

import Definitions.hex_84.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_FinrankRow
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JNoEig
import Theorems.hex_60.hex_2a.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_exists_cay
import Theorems.hex_51.hex_dd.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_line_of_spans
import Theorems.hex_36.hex_38.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_unitaryData
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a1.hex_e8.Thm_Formalism_L2_Ker_Base_thZeroMem
import Theorems.hex_47.hex_dc.Thm_Formalism_L2_Ker_Cd_Base_thZeroMem
import Theorems.hex_a4.hex_a0.Thm_Formalism_L2_Ker_Cd_Iop_eq
import Theorems.hex_45.hex_0f.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_al_col
import Theorems.hex_de.hex_a3.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_det_cjU
import Theorems.hex_86.hex_b4.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_det_row
import Theorems.hex_63.hex_8b.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_finrank_row
import Theorems.hex_de.hex_e0.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_formV_pos
import Theorems.hex_b1.hex_b4.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_form_col
import Theorems.hex_bb.hex_eb.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_lat_col
import Theorems.hex_88.hex_c5.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_map_col
import Theorems.hex_2b.hex_30.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_ne_cjU
import Theorems.hex_48.hex_50.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_iopSelf
import Theorems.hex_e8.hex_05.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_la_img
import Theorems.hex_44.hex_03.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_phiL_isom
import Theorems.hex_fa.hex_d8.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_pull_eq
import Theorems.hex_8f.hex_64.Thm_Formalism_L2_Ker_Iop_eq
import Theorems.hex_b8.hex_e8.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_gauss
import Theorems.hex_22.hex_df.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_mem_latA
import Theorems.hex_94.hex_92.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_reps
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_a5.hex_24.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_prod_const
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_3b.hex_d9.Thm_Formalism_L2_Th1_H_detCayley
import Theorems.hex_e8.hex_20.Thm_Formalism_L2_Th1_H_mem_latA
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist
import Theorems.hex_02.hex_9a.Thm_Formalism_L2_Th1_H_unitaryConstant
import Theorems.hex_d4.hex_f4.Thm_Formalism_L2_Th1_H_unitary_index
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_c1.hex_34.Thm_P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_area_pos__258334e76b6d
import Theorems.hex_02.hex_43.Thm_P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_formV_herm__43106ce10ee6
import Theorems.hex_68.hex_c5.Thm_P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_mem_ThSp_of__a76f6aeb6c65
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


section
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable {B : Cd.Base D cc δ}
private theorem eq_zero_of_phiU_symm_fixed {N N' : ℕ} (γ : Matrix.unitaryGroup (Fin N) D.host.E)
    (hγ : (1 - (γ : Matrix (Fin N) (Fin N) D.host.E)).det ≠ 0) (x : TaylorLogMetric.VC D N N')
    (hx : (phiU γ (1 : Matrix.unitaryGroup (Fin N') D.host.E)).symm x = x) : x = 0 := by
  funext τ
  have h := congrFun hx τ
  change (((1 : Matrix.unitaryGroup (Fin N') D.host.E) : Matrix (Fin N') (Fin N') D.host.E).map
    (TaylorLogMetric.embT D τ))ᴴ * of (x τ) * (γ : Matrix (Fin N) (Fin N) D.host.E).map (TaylorLogMetric.embT D τ) = x τ at h
  simp only [OneMemClass.coe_one, Matrix.map_one _ (map_zero _) (map_one _), conjTranspose_one,
    Matrix.one_mul] at h
  set Γ := (γ : Matrix (Fin N) (Fin N) D.host.E).map (TaylorLogMetric.embT D τ) with hΓ
  have hdet : IsUnit (Γ - 1).det := by
    rw [isUnit_iff_ne_zero]
    have e1 : Γ - 1 = ((γ : Matrix (Fin N) (Fin N) D.host.E) - 1).map (TaylorLogMetric.embT D τ) := by
      rw [hΓ, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
    have e2 : (((γ : Matrix (Fin N) (Fin N) D.host.E) - 1).map (TaylorLogMetric.embT D τ)).det =
        TaylorLogMetric.embT D τ ((γ : Matrix (Fin N) (Fin N) D.host.E) - 1).det :=
      (RingHom.map_det (TaylorLogMetric.embT D τ) _).symm
    rw [e1, e2, map_ne_zero, ← neg_sub, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hγ
  have hX : of (x τ) * (Γ - 1) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    exact sub_eq_zero.mpr h
  have h2 := congrArg (· * (Γ - 1)⁻¹) hX
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, Matrix.zero_mul] at h2
  exact h2
private theorem det_eq_det_pow_card_of_diagonal_copies {ι V V₁ : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁] (e : V ≃ₗ[ℂ] ι → V₁)
    (A : V →ₗ[ℂ] V) (A₁ : V₁ →ₗ[ℂ] V₁) (h : ∀ x i, e (A x) i = A₁ (e x i)) :
    LinearMap.det A = LinearMap.det A₁ ^ Fintype.card ι := by
  have hA : A = (e.symm : (ι → V₁) →ₗ[ℂ] V) ∘ₗ (LinearMap.pi fun i => A₁ ∘ₗ LinearMap.proj i) ∘ₗ
      (e.symm.symm : V →ₗ[ℂ] ι → V₁) := by
    apply LinearMap.ext
    intro x
    apply e.injective
    funext i
    simp [h]
  rw [hA, LinearMap.det_conj, LinearMap.det_pi, Finset.prod_const, Finset.card_univ]
private theorem relIdx_latA_ne_zero_of_copies {ι V V₁ : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V₁] [Module ℂ V₁] {e : V ≃ₗ[ℂ] ι → V₁} {H : Sesq V} {H₁ : Sesq V₁} {α : V → ℂ}
    {α₁ : V₁ → ℂ} {Λ : AddSubgroup V} {Λ₁ : AddSubgroup V₁} {δ Ae : V ≃ₗ[ℂ] V} {δ₁ Ae₁ : V₁ ≃ₗ[ℂ] V₁}
    (hc : Copies e H H₁ α α₁ Λ Λ₁ δ Ae δ₁ Ae₁) (i₀ : ι) {S : Finset V}
    (hS : IsReps (latA Λ δ Ae) Λ S) : relIdx (latA Λ₁ δ₁ Ae₁) Λ₁ ≠ 0 := by
  classical
  unfold relIdx AddSubgroup.relIndex
  have hfin : Finite (Λ₁ ⧸ (latA Λ₁ δ₁ Ae₁).addSubgroupOf Λ₁) := by
    let f : S → Λ₁ ⧸ (latA Λ₁ δ₁ Ae₁).addSubgroupOf Λ₁ := fun x =>
      QuotientAddGroup.mk ⟨e x.1 i₀, (hc.lat x.1).mp (hS.1 x.1 x.2) i₀⟩
    refine Finite.of_surjective f ?_
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H y₁ =>
      have hy : e.symm (fun _ => (y₁ : V₁)) ∈ Λ := (hc.lat _).mpr (fun i => by simp)
      obtain ⟨x, hx, hxy⟩ := hS.2.2 _ hy
      refine ⟨⟨x, hx⟩, ?_⟩
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      have h3 := (hc.mem_latA _).mp hxy i₀
      simp only [map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply] at h3
      simpa [f, neg_add_eq_sub] using h3
  exact AddSubgroup.index_ne_zero_of_finite
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
end
end

set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable {B : Cd.Base D cc δ}
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
theorem _root_.solution (hS : B.StdOK) (hL : B.LatAll) (hG : GaussRow B) {N N' : ℕ} (hN : Even N) (hN' : Even N')
    (hLat : Lat0IsLat B N N') (hSp : B.ThZeroSpans N N') (γ' : Matrix.unitaryGroup (Fin N') D.host.E)
    (hγ : (1 - (γ' : Matrix (Fin N') (Fin N') D.host.E)).det ≠ 0) : J2at B N N' γ' := by
  classical
  have h0 := B.thZeroMem hS N N'
  unfold J2at
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · have hsub : ∀ a b : AddSubgroup (TaylorLogMetric.VC D 0 N'), a = b := fun a b => Subsingleton.elim a b
    rw [hsub (TaylorLogMetric.La D B.tor (StandardLatticesGL3.stdL D 0) (SDLat.smulLat _ _)) (TaylorLogMetric.La D B.tor (StandardLatticesGL3.stdL D 0) (StandardLatticesGL3.stdL D N')),
      iopSelf D B.tor 0 N' _ _ (mem_ThSp_of' D B.tor _ _ h0), Nat.zero_div, pow_zero, one_smul]
    funext z
    simp only [TaylorLogMetric.pull]
    congr 1
    exact Subsingleton.elim _ _
  · have hpull : TaylorLogMetric.pull D B.tor 1 (γ' : Matrix (Fin N') (Fin N') D.host.E) (B.thZero N N') =
        pullInv (phiU (1 : Matrix.unitaryGroup (Fin N) D.host.E) γ') (B.thZero N N') := by
      unfold phiU
      exact pull_eq _ _ _ _ _ _ _
    rw [hpull]
    set δφ := phiU (1 : Matrix.unitaryGroup (Fin N) D.host.E) γ' with hδφ
    set δ₁ := phiU (cjU γ') (1 : Matrix.unitaryGroup (Fin 1) D.host.E) with hδ₁
    have hsymm : ∀ x j, colE D N N' (δφ.symm x) j = δ₁.symm (colE D N N' x j) := by
      intro x j
      have h5 := map_col γ' (δφ.symm x) j
      rw [LinearEquiv.apply_symm_apply] at h5
      rw [h5, LinearEquiv.symm_apply_apply]
    have hfix : ∀ x, δφ.symm x = x → x = 0 := by
      intro x hx
      apply (colE D N N').injective
      rw [map_zero]
      funext j
      apply eq_zero_of_phiU_symm_fixed (cjU γ') (ne_cjU γ' hγ)
      rw [← hsymm, hx]
    obtain ⟨Ae, hAe⟩ := exists_cay δφ hfix
    obtain ⟨Ae₁, hAe₁⟩ := exists_cay δ₁ (eq_zero_of_phiU_symm_fixed (cjU γ') (ne_cjU γ' hγ))
    have hU := unitaryData hL hN hN' 1 γ' Ae hAe
    have hc : Copies (colE D N N') (Ker.formV (TaylorLogMetric.area (TaylorLogMetric.tor0 D cc δ).abelian₂) D.what₂.Tau N N')
        (Ker.formV (TaylorLogMetric.area (TaylorLogMetric.tor0 D cc δ).abelian₂) D.what₂.Tau N' 1) (TaylorLogMetric.al D (TaylorLogMetric.tor0 D cc δ))
        (TaylorLogMetric.al D (TaylorLogMetric.tor0 D cc δ)) (La0 B N N') (La0 B N' 1) δφ Ae δ₁ Ae₁ := by
      refine ⟨form_col _ N N', al_col B hS N N', lat_col B N N', map_col γ', ?_⟩
      intro x j
      rw [hAe, hAe₁, map_sub, Pi.sub_apply, hsymm]
    obtain ⟨-, hidx⟩ := unitary_index _ _ _ _ _ _ hLat hU
    have hdetA0 : LinearMap.det (Ae : TaylorLogMetric.VC D N N' →ₗ[ℂ] TaylorLogMetric.VC D N N') ≠ 0 :=
      (LinearEquiv.isUnit_det' Ae).ne_zero
    have hV : relIdx (latA (La0 B N N') δφ Ae) (La0 B N N') ≠ 0 := by
      intro h6
      rw [h6] at hidx
      have h7 : (relIdx (imgLat (δφ : TaylorLogMetric.VC D N N' →ₗ[ℂ] TaylorLogMetric.VC D N N') (La0 B N N')) (La0 B N N') : ℝ) ≠ 0 := by
        exact_mod_cast hU.idx₁
      have h8 : ‖LinearMap.det (Ae : TaylorLogMetric.VC D N N' →ₗ[ℂ] TaylorLogMetric.VC D N N')‖ ^ 2 ≠ 0 :=
        pow_ne_zero _ (norm_ne_zero_iff.mpr hdetA0)
      push_cast at hidx
      exact (mul_ne_zero h7 h8) hidx.symm
    obtain ⟨⟨SV, hSV⟩, -⟩ := repsExist _ _ _ hV
    have hidx₁ := relIdx_latA_ne_zero_of_copies hc ⟨0, hpos⟩ hSV
    obtain ⟨⟨S₁, hS₁⟩, -⟩ := repsExist _ _ _ hidx₁
    have hK := unitaryConstant _ _ _ _ δφ Ae hLat hU (line_of_spans hSp) (prodReps (colE D N N') S₁)
      (hc.reps hS₁) _ h0
    have himg : imgLat (δφ : TaylorLogMetric.VC D N N' →ₗ[ℂ] TaylorLogMetric.VC D N N') (La0 B N N') =
        TaylorLogMetric.La D B.tor (StandardLatticesGL3.stdL D N) (SDLat.smulLat (γ' : Matrix (Fin N') (Fin N') D.host.E) (StandardLatticesGL3.stdL D N')) := by
      rw [hδφ]
      unfold phiU
      rw [la_img]
      simp only [OneMemClass.coe_one, Examples₂.smulLat_one]
    rw [hK, Iop_eq, ← himg, hc.gauss hS₁.1, det_eq_det_pow_card_of_diagonal_copies (colE D N N') _ _ hc.cay, Fintype.card_fin]
    congr 1
    have hconj := detCayley _ _ (formV_herm' _ _ N' 1) (formV_pos (area_pos' B) _ N' 1) δ₁ Ae₁
      (by rw [hδ₁]; unfold phiU; exact phiL_isom _ _ _ _ _ _ _) hAe₁
    rw [finrank_row, hδ₁, det_row, (hN'.mul_left _).neg_one_pow, one_mul, det_cjU] at hconj
    simp only [star_star] at hconj
    have hg := hG N' (cjU γ') Ae₁ hN' hAe₁ S₁ hS₁
    have ha0 : LinearMap.det (Ae₁ : TaylorLogMetric.VC D N' 1 →ₗ[ℂ] TaylorLogMetric.VC D N' 1) ≠ 0 :=
      (LinearEquiv.isUnit_det' Ae₁).ne_zero
    set a := LinearMap.det (Ae₁ : TaylorLogMetric.VC D N' 1 →ₗ[ℂ] TaylorLogMetric.VC D N' 1) with ha
    set g := gaussC (Ker.formV (TaylorLogMetric.area (TaylorLogMetric.tor0 D cc δ).abelian₂) D.what₂.Tau N' 1) (TaylorLogMetric.al D (TaylorLogMetric.tor0 D cc δ)) Ae₁ S₁ with hgdef
    have key : ((‖a‖ : ℂ) / a * g) ^ 2 = ∏ τ : D.what₂.Tau, (TaylorLogMetric.embT D τ) (γ' : Matrix (Fin N') (Fin N') D.host.E).det := by
      rw [mul_pow, div_pow, hg, mul_one]
      have hn : ((‖a‖ : ℂ)) ^ 2 = a * (starRingEnd ℂ) a := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        ring
      rw [hn, hconj]
      field_simp
    obtain ⟨m, hm⟩ := hN
    subst hm
    rw [show (m + m) / 2 = m by omega, ← key, ← pow_mul, norm_pow, Complex.ofReal_pow, mul_pow, div_pow]
    ring_nf
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J

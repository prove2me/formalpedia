-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.KFin.avgKFin_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:55.682509+00:00
-- url     : https://prove2.me/submissions/7aa83107-a291-4c6b-8a0d-f67ae237e0a8

import Definitions.hex_c5.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_TotalDegreeBindLe
import Definitions.hex_22.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfKFin
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fa.hex_f9.Thm_Formalism_IndefR_Tow_OrbStPf_pds_cons
import Theorems.hex_e3.hex_7d.Thm_Formalism_IndefR_Tow_OrbStPf_pds_nil
import Theorems.hex_0d.hex_ca.Thm_Formalism_IndefR_Tow_SobPf_KFin_evalMatrix_eq_sum_monomial
import Theorems.hex_80.hex_54.Thm_Formalism_IndefR_Tow_SobPf_KFin_finite_Mon
import Theorems.hex_c8.hex_93.Thm_Formalism_IndefR_Tow_SobPf_KFin_integrable_avg
import Theorems.hex_4d.hex_38.Thm_Formalism_IndefR_Tow_SobPf_KFin_totalDegree_bind_le
import Theorems.hex_81.hex_44.Thm_Formalism_IndefR_Tow_SobPf_continuous_evP
import Theorems.hex_07.hex_95.Thm_Formalism_IndefR_Tow_SobPf_det_G_unit
import Theorems.hex_c1.hex_48.Thm_Formalism_IndefR_Tow_SobPf_det_UH_unit
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_78.hex_c3.Thm_P2M_Formalism_IndefR_Tow_SobPf_KFin_evalMatrix_bind__mulLeft_7f02e4d7fe51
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.IndefR.Tow.OrbStPf.pds_cons
attribute [local simp] Formalism.IndefR.Tow.OrbStPf.pds_nil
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



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
open Formalism.IndefR.Tow.SobPf.KFin
namespace Formalism.IndefR.Tow.SobPf.KFin
theorem _root_.solution : AvgKFin := by
  intro n H _ _ _ G s π hs hπ μ hμ q w
  classical
  have := hμ.1
  set N := q.totalDegree with hN
  let e : (Var n →₀ ℕ) → H := fun m => ∫ k, evP (MvPolynomial.monomial m 1) k • π (Matrix.of k) w ∂μ
  let W : Submodule ℂ H := Submodule.span ℂ (e '' Mon n N)
  have hfin : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ ((finite_Mon n N).image e)
  have hmemW : ∀ q' : MvPolynomial (Var n) ℂ, q'.totalDegree ≤ N →
      (∫ k, evP q' k • π (Matrix.of k) w ∂μ) ∈ W := by
    intro q' hq'
    have hint : ∀ m : Var n →₀ ℕ,
        Integrable (fun k => evP (MvPolynomial.monomial m 1) k • π (Matrix.of k) w) μ :=
      fun m => integrable_avg hs hπ hμ (continuous_evP _) w
    have e1 : (fun k => evP q' k • π (Matrix.of k) w) = fun k => ∑ m ∈ q'.support,
        q'.coeff m • (evP (MvPolynomial.monomial m 1) k • π (Matrix.of k) w) := by
      funext k
      rw [evalMatrix_eq_sum_monomial q' k, Finset.sum_smul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_smul]
    have hint' : ∀ m ∈ q'.support, Integrable
        (fun k => q'.coeff m • (evP (MvPolynomial.monomial m 1) k • π (Matrix.of k) w)) μ :=
      fun m _ => (hint m).smul (q'.coeff m)
    rw [e1, integral_finset_sum _ hint']
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [integral_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, ?_, rfl⟩)
    exact (MvPolynomial.le_totalDegree hm).trans hq'
  refine ⟨W, hfin, hmemW q le_rfl, ?_⟩
  intro k₀ hk₀ x hx
  have hG := det_G_unit hs
  have hk₀d := det_UH_unit hG hk₀.1
  have key : ∀ q' : MvPolynomial (Var n) ℂ, π k₀ (∫ k, evP q' k • π (Matrix.of k) w ∂μ) =
      ∫ k, evP (MvPolynomial.bind₁ (subst k₀⁻¹) q') k • π (Matrix.of k) w ∂μ := by
    intro q'
    rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_avg hs hπ hμ (continuous_evP _) w)]
    have hT : Continuous fun k : Fin n → Fin n → ℂ => Matrix.of.symm (k₀ * Matrix.of k) :=
      (continuous_const.matrix_mul continuous_id : Continuous fun k : Matrix (Fin n) (Fin n) ℂ => k₀ * k)
    let F : (Fin n → Fin n → ℂ) → H := fun k' =>
      evP (MvPolynomial.bind₁ (subst k₀⁻¹) q') k' • π (Matrix.of k') w
    have hFm : AEStronglyMeasurable F (μ.map fun k => Matrix.of.symm (k₀ * Matrix.of k)) := by
      rw [hμ.2.2.1 k₀ hk₀]; exact (integrable_avg hs hπ hμ (continuous_evP _) w).1
    have h1 : ∫ k', F k' ∂μ = ∫ k, F (Matrix.of.symm (k₀ * Matrix.of k)) ∂μ := by
      conv_lhs => rw [← hμ.2.2.1 k₀ hk₀]
      exact integral_map hT.aemeasurable hFm
    show _ = ∫ k', F k' ∂μ
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hμ.2.1] with k hk
    simp only [F]
    rw [evalMatrix_bind₁_mulLeft, Equiv.apply_symm_apply, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hk₀d, Matrix.one_mul,
      Equiv.symm_apply_apply, hπ.2.1 _ hk₀.1 _ hk.1, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.map_smul]
  have hstep : ∀ m ∈ Mon n N, π k₀ (e m) ∈ W := by
    intro m hm
    show π k₀ (∫ k, evP (MvPolynomial.monomial m 1) k • π (Matrix.of k) w ∂μ) ∈ W
    rw [key]
    refine hmemW _ ((totalDegree_bind_le _ _).trans ?_)
    rw [MvPolynomial.totalDegree_monomial m one_ne_zero]
    exact hm
  have hle : W ≤ W.comap (π k₀ : H →ₗ[ℂ] H) := by
    show Submodule.span ℂ (e '' Mon n N) ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    exact hstep m hm
  exact hle hx
end Formalism.IndefR.Tow.SobPf.KFin

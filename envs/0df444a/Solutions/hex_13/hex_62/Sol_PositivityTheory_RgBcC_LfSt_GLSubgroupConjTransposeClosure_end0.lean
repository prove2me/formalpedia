-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure.end0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:39:07.804166+00:00
-- url     : https://prove2.me/submissions/d99fd496-ecc3-487e-9032-0187da0c2da8

import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_27.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeStructure
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_8a.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_UnitaryMemGLs
import Theorems.hex_6d.hex_69.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_hOf_oPt
import Theorems.hex_6c.hex_26.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_oPt_mem
import Theorems.hex_8a.hex_a8.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_thE_val
import Theorems.hex_6e.hex_22.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_map_thE
import Theorems.hex_e2.hex_99.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_mem_GLs_mul
import Theorems.hex_fe.hex_4a.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_inv_mem_GLs
import Theorems.hex_db.hex_6e.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_cT_mem_GLs
import Theorems.hex_53.hex_31.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_one_mem_GLs
import Theorems.hex_71.hex_16.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_unitary_mem_GLs
import Theorems.hex_6e.hex_da.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_lg_cT_inv
import Theorems.hex_67.hex_17.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_lg_diag_mul
import Theorems.hex_62.hex_e0.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_trL_apply
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_c9.hex_64.Thm_Formalism_DivisionValues_exponent_index_lattice_hstar
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_87.hex_5e.Thm_GlobalTheory_CompanionTheory_ConeHaar_cone_open
import Theorems.hex_de.hex_7c.Thm_GlobalTheory_CompanionTheory_LengthGL_contDiffOn_inv
import Theorems.hex_b0.hex_4a.Thm_GlobalTheory_CompanionTheory_LengthGL_isCompact_G
import Theorems.hex_d5.hex_1d.Thm_GlobalTheory_CompanionTheory_LengthGL_mem_GLs_val
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate NNReal ComplexOrder
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure
open PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure._p2m_local_instance_4470342760_19
attribute [local instance] PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure._p2m_local_instance_4470342760_21
attribute [local instance] PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure._p2m_local_instance_4470342760_23
attribute [local instance] PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure._p2m_local_instance_4470342760_26
namespace PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure
theorem _root_.solution : End0 := by
  intro n lam E Fr ε ι S Γ T hCx _ _ μ _ σ c hσ hσ2 hform k val hkc hkeq hkΓ hksupp heig d z hd hz hz2
  obtain ⟨Rk, hRk⟩ := hksupp
  have hdG : d.val ∈ GLs n := GlobalTheory.CompanionTheory.LengthGL.mem_GLs_val d

  set F : Mat n → ℂ := fun y =>
    LinearMap.trace ℂ E.V ((Γ * S 0 * (k (d.val * yᴴ⁻¹) * Γ * T * Fr y⁻¹) : E.V →L[ℂ] E.V) : E.V →ₗ[ℂ] E.V) with hFdef

  have hu0 : σ (oPt n) * (σ (oPt n))ᴴ = 1 := by rw [hσ2 _ oPt_mem, hOf_oPt]
  have hu0' : (σ (oPt n))ᴴ * σ (oPt n) = 1 := mul_eq_one_comm.mp hu0
  set U0 : Matrix.unitaryGroup (Fin n) ℂ := ⟨σ (oPt n), Matrix.mem_unitaryGroup_iff.2 hu0⟩ with hU0
  have hU0inv : (σ (oPt n))⁻¹ = (U0⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 := by
    rw [Matrix.inv_eq_left_inv hu0']; rfl

  have hpt : ∀ v ∈ cone n,
      LinearMap.trace ℂ E.V ((Γ * S 0 * Kc σ c Fr k Γ T d.val (oPt n, v) : E.V →L[ℂ] E.V) : E.V →ₗ[ℂ] E.V) =
        F (σ v) * ((c : ℂ) * ((hOf v).det ^ n)⁻¹) := by
    intro v hv
    have hyG : σ v ∈ GLs n := GlobalTheory.CompanionTheory.ConeHaar.det_ne_of_gram (hσ2 v hv) hv
    have hmem : d.val * (σ v)ᴴ⁻¹ ∈ GLs n := mem_GLs_mul hdG (inv_mem_GLs (cT_mem_GLs hyG))
    have hk1 : k ((σ (oPt n))⁻¹ * d.val * (σ v)ᴴ⁻¹) = E.ρ U0⁻¹ * k (d.val * (σ v)ᴴ⁻¹) := by
      have h := hkeq _ hmem U0⁻¹ 1
      rw [map_one, mul_one] at h
      rw [← h, hU0inv, mul_assoc]; simp
    have hFr0 : Fr (σ (oPt n)) = E.ρ U0 := hCx.onK U0
    have hρ : E.ρ U0 * E.ρ U0⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hKf : Kf Fr k Γ T d.val (σ (oPt n)) (σ v) = k (d.val * (σ v)ᴴ⁻¹) * Γ * T * Fr (σ v)⁻¹ := by
      unfold Kf
      rw [hk1, hFr0, ← mul_assoc (E.ρ U0), hρ, one_mul]
    simp only [Kc]
    rw [hKf, mul_smul_comm, ContinuousLinearMap.coe_smul, map_smul, smul_eq_mul, mul_comm]

  have hcont_ci : ContinuousOn (fun y : Mat n => yᴴ⁻¹) (GLs n) := by
    have h1 : ContinuousOn (fun y : Mat n => y⁻¹) (GLs n) :=
      GlobalTheory.CompanionTheory.LengthGL.contDiffOn_inv.continuousOn
    have h2 : Continuous (fun y : Mat n => yᴴ) := continuous_id.matrix_conjTranspose
    exact h1.comp h2.continuousOn fun y hy => cT_mem_GLs hy
  have hcont_k : ContinuousOn (fun y : Mat n => k (d.val * yᴴ⁻¹)) (GLs n) :=
    hkc.comp (continuousOn_const.mul hcont_ci) fun y hy => mem_GLs_mul hdG (inv_mem_GLs (cT_mem_GLs hy))
  have hcont_Fr : ContinuousOn (fun y : Mat n => Fr y⁻¹) (GLs n) :=
    hCx.smooth.continuousOn.comp GlobalTheory.CompanionTheory.LengthGL.contDiffOn_inv.continuousOn fun y hy => inv_mem_GLs hy
  have hcont_B : ContinuousOn (fun y : Mat n => k (d.val * yᴴ⁻¹) * Γ * T * Fr y⁻¹) (GLs n) :=
    ((hcont_k.mul continuousOn_const).mul continuousOn_const).mul hcont_Fr
  have hFcont : ContinuousOn F (GLs n) := by
    have := (trL (Γ * S 0)).continuous.comp_continuousOn hcont_B
    exact this
  have hkz : ∀ y ∈ GLs n, Rk < lg y → k (d.val * yᴴ⁻¹) = 0 := by
    intro y hy hlt
    apply hRk _ (mem_GLs_mul hdG (inv_mem_GLs (cT_mem_GLs hy)))
    rw [hd, lg_diag_mul hz, lg_cT_inv hy]; exact hlt
  have hFsupp : ∃ R, ∀ y ∈ GLs n, R < lg y → F y = 0 :=
    ⟨Rk, fun y hy hlt => by simp only [hFdef, hkz y hy hlt, zero_mul, mul_zero, ContinuousLinearMap.coe_zero, map_zero]⟩
  have hFinv : ∀ y ∈ GLs n, ∀ κ : Matrix.unitaryGroup (Fin n) ℂ, F (y * κ.1) = F y := by
    intro y hy κ
    have hκ : κ.1 * star κ.1 = 1 := Matrix.mem_unitaryGroup_iff.1 κ.2
    have hκ' : star κ.1 * κ.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 κ.2
    have hci : (y * κ.1)ᴴ⁻¹ = yᴴ⁻¹ * κ.1 := by
      have hstar : (κ.1)ᴴ⁻¹ = κ.1 := by
        rw [← Matrix.star_eq_conjTranspose]; exact Matrix.inv_eq_right_inv hκ'
      rw [Matrix.conjTranspose_mul, Matrix.mul_inv_rev, hstar]
    have hinvκ : (y * κ.1)⁻¹ = (κ⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 * y⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hκ']; rfl
    have hmem : d.val * yᴴ⁻¹ ∈ GLs n := mem_GLs_mul hdG (inv_mem_GLs (cT_mem_GLs hy))
    have hk2 : k (d.val * (y * κ.1)ᴴ⁻¹) = k (d.val * yᴴ⁻¹) * E.ρ κ := by
      have h := hkeq _ hmem 1 κ
      rw [map_one, one_mul] at h
      rw [hci, ← h]; congr 1; simp [mul_assoc]
    have hFr2 : Fr (y * κ.1)⁻¹ = E.ρ κ⁻¹ * Fr y⁻¹ := by
      rw [hinvκ, hCx.mul _ (unitary_mem_GLs _) _ (inv_mem_GLs hy), hCx.onK]
    have hΓρ : Γ * E.ρ κ = E.ρ κ * Γ := by rw [← hCx.onK κ]; exact hCx.ΓFr _ (unitary_mem_GLs κ)
    have hTρ : T * E.ρ κ = E.ρ κ * T := hCx.TK κ
    have hρρ : E.ρ κ * E.ρ κ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hop : k (d.val * yᴴ⁻¹) * E.ρ κ * Γ * T * (E.ρ κ⁻¹ * Fr y⁻¹) = k (d.val * yᴴ⁻¹) * Γ * T * Fr y⁻¹ := by
      simp only [mul_assoc]
      rw [← mul_assoc (E.ρ κ) Γ, ← hΓρ, mul_assoc Γ (E.ρ κ), ← mul_assoc (E.ρ κ) T, ← hTρ, mul_assoc T (E.ρ κ),
        ← mul_assoc (E.ρ κ) (E.ρ κ⁻¹), hρρ, one_mul]
    simp only [hFdef]
    rw [hk2, hFr2, hop]

  have hcone : ∫ v in cone n,
      LinearMap.trace ℂ E.V ((Γ * S 0 * Kc σ c Fr k Γ T d.val (oPt n, v) : E.V →L[ℂ] E.V) : E.V →ₗ[ℂ] E.V) =
        ∫ y : G n, F y.val ∂μ := by
    rw [setIntegral_congr_fun (GlobalTheory.CompanionTheory.ConeHaar.cone_open n).measurableSet hpt, hform F hFcont hFsupp hFinv,
      ← integral_const_mul]
    congr 1; funext v; ring
  rw [hcone]

  set B : G n → (E.V →L[ℂ] E.V) := fun y => k (d.val * (y.val)ᴴ⁻¹) * Γ * T * Fr (y.val)⁻¹ with hBdef
  have hBcont : Continuous B :=
    hcont_B.comp_continuous Units.continuous_val fun y => GlobalTheory.CompanionTheory.LengthGL.mem_GLs_val y
  have hBsupp : HasCompactSupport B :=
    HasCompactSupport.intro (GlobalTheory.CompanionTheory.LengthGL.isCompact_G (n := n) Rk) fun y hy => by
      simp only [Set.mem_setOf_eq, not_le] at hy
      simp only [hBdef, hkz _ (GlobalTheory.CompanionTheory.LengthGL.mem_GLs_val y) hy, zero_mul]
  have hBint : Integrable B μ := hBcont.integrable_of_hasCompactSupport hBsupp
  have hIF : ∫ y : G n, F y.val ∂μ = trL (Γ * S 0) (∫ y, B y ∂μ) := by
    rw [← (trL (Γ * S 0)).integral_comp_comm hBint]
    rfl

  have hkey : (∫ y, B y ∂μ) * S 0 = val (infOf lam) • (Fr d.val * T * S 0) := by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.integral_apply hBint (S 0 w)]
    set v := Fr d.val (T (S 0 w)) with hv
    have hS0v : S 0 v = v := by
      rw [hv]
      have e1 : S 0 (Fr d.val (T (S 0 w))) = (S 0 * Fr d.val) (T (S 0 w)) := rfl
      rw [e1, hCx.sym_zero_comm_frame _ hdG, ContinuousLinearMap.mul_apply]
      have e2 : S 0 (T (S 0 w)) = (S 0 * T) (S 0 w) := rfl
      rw [e2, ← hCx.time_comm_sym_zero, ContinuousLinearMap.mul_apply]
      have e3 : S 0 (S 0 w) = (S 0 * S 0) w := rfl
      rw [e3, hCx.S0sq]
    set f : Mat n → E.V := fun x => Fr x⁻¹ (S 0 v) with hfdef
    set hh : G n → E.V := fun y' => k y'.val (Fr ((y'.val)⁻¹ * d.val) (T (S 0 w))) with hhdef
    have hBw : ∀ y : G n, B y (S 0 w) = hh (d * thE y) := by
      intro y
      have hyG := GlobalTheory.CompanionTheory.LengthGL.mem_GLs_val y
      have hcG : (y.val)ᴴ ∈ GLs n := cT_mem_GLs hyG
      have hθ : T (Fr (y.val)⁻¹ (S 0 w)) = Fr (y.val)ᴴ (T (S 0 w)) := by
        have h := hCx.S0θ _ hcG
        rw [Matrix.conjTranspose_conjTranspose] at h
        have := congrArg (fun A : E.V →L[ℂ] E.V => A w) h
        simpa [ContinuousLinearMap.mul_apply] using this
      have hΓ : Γ (Fr (y.val)ᴴ (T (S 0 w))) = Fr (y.val)ᴴ (T (S 0 w)) := by
        have h1 : Γ (Fr (y.val)ᴴ (T (S 0 w))) = Fr (y.val)ᴴ (Γ (T (S 0 w))) := by
          have := congrArg (fun A : E.V →L[ℂ] E.V => A (T (S 0 w))) (hCx.ΓFr _ hcG)
          simpa [ContinuousLinearMap.mul_apply] using this
        have h2 : Γ (T (S 0 w)) = T (Γ (S 0 w)) := by
          have := congrArg (fun A : E.V →L[ℂ] E.V => A (S 0 w)) hCx.ΓT
          simpa [ContinuousLinearMap.mul_apply] using this
        have h3 : Γ (S 0 w) = S 0 w := by
          have := congrArg (fun A : E.V →L[ℂ] E.V => A w) hCx.S0Γ
          simpa [ContinuousLinearMap.mul_apply] using this
        rw [h1, h2, h3]
      have hval : (d * thE y).val = d.val * (y.val)ᴴ⁻¹ := by rw [Units.val_mul, thE_val]
      have hinv : ((d * thE y).val)⁻¹ * d.val = (y.val)ᴴ := by
        rw [hval, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hcG), mul_assoc,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdG), mul_one]
      simp only [hBdef, hhdef, ContinuousLinearMap.mul_apply]
      rw [hθ, hΓ, hinv, hval]
    have hmp : MeasurePreserving (thE (n := n)) μ μ := ⟨thE.continuous.measurable, map_thE μ⟩
    have hI1 : ∫ y, B y (S 0 w) ∂μ = ∫ y, hh y ∂μ := by
      simp only [hBw]
      rw [hmp.integral_comp thE.toHomeomorph.measurableEmbedding (fun y => hh (d * y))]
      exact integral_mul_left_eq_self hh d
    have hfCE : f ∈ CE E := by
      refine ⟨?_, fun g hg κ => ?_⟩
      · have h1 : ContDiffOn ℝ ∞ (fun x : Mat n => Fr x⁻¹) (GLs n) :=
          hCx.smooth.comp GlobalTheory.CompanionTheory.LengthGL.contDiffOn_inv fun y hy => inv_mem_GLs hy
        exact ((ContinuousLinearMap.apply ℂ E.V (S 0 v)).restrictScalars ℝ).contDiff.comp_contDiffOn h1
      · have hκ' : star κ.1 * κ.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 κ.2
        have hinvκ : (g * κ.1)⁻¹ = (κ⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 * g⁻¹ := by
          rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hκ']; rfl
        simp only [hfdef]
        rw [hinvκ, hCx.mul _ (unitary_mem_GLs _) _ (inv_mem_GLs hg), hCx.onK, ContinuousLinearMap.mul_apply]
    have hact : act μ E k f 1 = val (infOf lam) • f 1 := heig (infOf lam) f hfCE (hCx.eig v) 1 one_mem_GLs
    have hI2 : ∫ y, hh y ∂μ = act μ E k f 1 := by
      unfold act
      congr 1; funext y
      have hyG := GlobalTheory.CompanionTheory.LengthGL.mem_GLs_val y
      simp only [hhdef, hfdef, one_mul, hS0v]
      rw [hCx.mul _ (inv_mem_GLs hyG) _ hdG, ContinuousLinearMap.mul_apply]
    have hf1 : f 1 = v := by simp only [hfdef, inv_one, hCx.one, ContinuousLinearMap.one_apply, hS0v]
    rw [hI1, hI2, hact, hf1, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  rw [hIF, trL_apply, hCx.S0Γ, ContinuousLinearMap.coe_mul, LinearMap.trace_mul_comm, ← ContinuousLinearMap.coe_mul,
    hkey, ContinuousLinearMap.coe_smul, map_smul, smul_eq_mul]
  congr 1
  rw [ContinuousLinearMap.coe_mul, LinearMap.trace_mul_comm, ← ContinuousLinearMap.coe_mul, ← mul_assoc, hd]
  exact hCx.char z hz hz2
end PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure

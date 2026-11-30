-- Prove2me | solution 1 for GlobalTheory.GramHeight.minors_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:54:32.856458+00:00
-- url     : https://prove2.me/submissions/927980ca-830a-47fd-8910-fb9ad6f35671

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_29.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinorsStatement
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivIntegral
import Theorems.hex_b6.hex_ac.Thm_GlobalTheory_GramHeight_max_mul_le
import Theorems.hex_9b.hex_e3.Thm_P2M_GlobalTheory_GramHeight_one_le_prod__98ba5751be98
import Theorems.hex_fa.hex_6b.Thm_GlobalTheory_GramHeight_PP_inv_le
import Theorems.hex_e1.hex_8f.Thm_GlobalTheory_GramHeight_lead_integral
import Theorems.hex_62.hex_46.Thm_GlobalTheory_GramHeight_equiv_integral
import Theorems.hex_e2.hex_2c.Thm_GlobalTheory_GramHeight_one_le_QQ
import Theorems.hex_1a.hex_a5.Thm_GlobalTheory_GramHeight_rho_bounds
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_6d.hex_d8.Thm_GlobalTheory_LoopV_Cover_Deep_trans
import Theorems.hex_59.hex_6b.Thm_GlobalTheory_RealPlaces_one_le_rdE
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_real_places_facts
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GramHeight
variable (D : D7)
namespace GlobalTheory.GramHeight
theorem _root_.solution (Z Z₂ : GramM D) (h : ∀ a b, IsIntegral ℤ (Z a b)) (he : ZEquiv Z Z₂) {c Y : ℝ} (hc : 1 ≤ c)
    (hY : D.host.rdE ^ (2 * (D.R.rS + 1) ^ 2) ≤ Y) {j : ℕ} (I J : Fin j ↪o Fin (D.R.rS + 1))
    (hb : ∀ τ, ‖embS D τ (Z₂.submatrix I J).det‖ ≤ c * ∏ l ∈ Finset.Icc 1 (D.R.rS + 1),
      (max 1 ‖embS D τ (leadMinorE Z l)‖ * max 1 ‖embS D τ (leadMinorE Z l)‖⁻¹)) :
    ∏ τ, max 1 (UnitaryVolumeMass.absMinor D Z₂ I J τ) ≤ (Y * c) ^ D.R.f * QQ D Z ^ 2 ∧
    ∏ τ, max 1 (UnitaryVolumeMass.absMinor D Z₂ I J τ)⁻¹ ≤ (Y * c) ^ D.R.f * QQ D Z ^ 2 := by
  have hrd : 1 ≤ D.host.rdE := GlobalTheory.RealPlaces.one_le_rdE D
  have hY1 : 1 ≤ Y := le_trans (one_le_pow₀ hrd) hY
  have hcard : Fintype.card D.what₂.Tau = D.R.f := (GlobalTheory.real_places_facts D).1
  have hint : ∀ l, IsIntegral ℤ (leadMinorE Z l) := fun l => lead_integral D Z h l
  have hZ2 : ∀ a b, IsIntegral ℤ (Z₂ a b) := equiv_integral D h he
  have hμ : IsIntegral ℤ (Z₂.submatrix I J).det := by
    let S := integralClosure ℤ D.host.E
    let M : Matrix (Fin j) (Fin j) S := fun a b => ⟨Z₂ (I a) (J b), hZ2 _ _⟩
    have hM : (algebraMap S D.host.E).mapMatrix M = Z₂.submatrix I J := by ext a b; rfl
    rw [← hM, ← RingHom.map_det]
    exact (M.det).2
  have hX1 : ∀ τ, 1 ≤ (∏ l ∈ Finset.Icc 1 (D.R.rS + 1), (max 1 ‖embS D τ (leadMinorE Z l)‖ * max 1 ‖embS D τ (leadMinorE Z l)‖⁻¹)) :=
    fun τ => one_le_prod' _ _ (fun l _ => one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
  have hXprod : ∏ τ, (∏ l ∈ Finset.Icc 1 (D.R.rS + 1), (max 1 ‖embS D τ (leadMinorE Z l)‖ * max 1 ‖embS D τ (leadMinorE Z l)‖⁻¹)) ≤ QQ D Z ^ 2 := by
    rw [Finset.prod_comm]
    simp only [Finset.prod_mul_distrib]
    have h2 : ∏ l ∈ Finset.Icc 1 (D.R.rS + 1), ∏ τ, max 1 ‖embS D τ (leadMinorE Z l)‖⁻¹ ≤ QQ D Z :=
      Finset.prod_le_prod (fun l _ => Finset.prod_nonneg (fun τ _ => le_trans zero_le_one (le_max_left _ _)))
        (fun l _ => PP_inv_le D (hint l))
    rw [sq]
    exact mul_le_mul (le_of_eq rfl) h2
      (Finset.prod_nonneg (fun l _ => Finset.prod_nonneg (fun τ _ => le_trans zero_le_one (le_max_left _ _))))
      (le_trans zero_le_one (one_le_QQ D Z))
  have hPPμ : PP D (Z₂.submatrix I J).det ≤ c ^ D.R.f * QQ D Z ^ 2 := by
    calc PP D (Z₂.submatrix I J).det = ∏ τ, max 1 ‖embS D τ (Z₂.submatrix I J).det‖ := rfl
      _ ≤ ∏ τ, (c * (∏ l ∈ Finset.Icc 1 (D.R.rS + 1), (max 1 ‖embS D τ (leadMinorE Z l)‖ * max 1 ‖embS D τ (leadMinorE Z l)‖⁻¹))) :=
          Finset.prod_le_prod (fun τ _ => le_trans zero_le_one (le_max_left _ _))
            (fun τ _ => max_le (one_le_mul_of_one_le_of_one_le hc (hX1 τ)) (hb τ))
      _ = c ^ D.R.f * ∏ τ, (∏ l ∈ Finset.Icc 1 (D.R.rS + 1), (max 1 ‖embS D τ (leadMinorE Z l)‖ * max 1 ‖embS D τ (leadMinorE Z l)‖⁻¹)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
      _ ≤ c ^ D.R.f * QQ D Z ^ 2 := mul_le_mul_of_nonneg_left hXprod (by positivity)
  have hR0 : 0 < (∏ a, (rhoF D (I a) * rhoF D (J a))) := Finset.prod_pos (fun a _ => mul_pos (rho_bounds D _).1 (rho_bounds D _).1)
  have hR1 : (∏ a, (rhoF D (I a) * rhoF D (J a))) ≤ 1 := by
    refine Finset.prod_le_one (fun a _ => mul_nonneg (rho_bounds D _).1.le (rho_bounds D _).1.le) (fun a _ => ?_)
    have h1 := rho_bounds D (I a)
    have h2 := rho_bounds D (J a)
    nlinarith [h1.1, h1.2.1, h2.1, h2.2.1]
  have hj : j ≤ D.R.rS + 1 := by simpa using Fintype.card_le_of_embedding I.toEmbedding
  have hRinv : (∏ a, (rhoF D (I a) * rhoF D (J a)))⁻¹ ≤ Y := by
    rw [← Finset.prod_inv_distrib]
    calc ∏ a, (rhoF D (I a) * rhoF D (J a))⁻¹ ≤ ∏ _a : Fin j, (D.host.rdE ^ (D.R.rS + 1) * D.host.rdE ^ (D.R.rS + 1)) := by
          refine Finset.prod_le_prod (fun a _ => ?_) (fun a _ => ?_)
          · exact inv_nonneg.mpr (mul_nonneg (rho_bounds D _).1.le (rho_bounds D _).1.le)
          · rw [mul_inv]
            exact mul_le_mul (rho_bounds D _).2.2 (rho_bounds D _).2.2 (inv_nonneg.mpr (rho_bounds D _).1.le) (by positivity)
      _ = D.host.rdE ^ (2 * (D.R.rS + 1) * j) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add, ← pow_mul]; ring_nf
      _ ≤ D.host.rdE ^ (2 * (D.R.rS + 1) ^ 2) := pow_le_pow_right₀ hrd (by nlinarith)
      _ ≤ Y := hY
  constructor
  · calc ∏ τ, max 1 (UnitaryVolumeMass.absMinor D Z₂ I J τ) ≤ ∏ τ, max 1 ‖embS D τ (Z₂.submatrix I J).det‖ := by
          refine Finset.prod_le_prod (fun τ _ => le_trans zero_le_one (le_max_left _ _)) (fun τ _ => max_le_max le_rfl ?_)
          simp only [UnitaryVolumeMass.absMinor]
          exact mul_le_of_le_one_right (norm_nonneg _) hR1
      _ = PP D (Z₂.submatrix I J).det := rfl
      _ ≤ c ^ D.R.f * QQ D Z ^ 2 := hPPμ
      _ ≤ (Y * c) ^ D.R.f * QQ D Z ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hY1)) (by positivity)
  · calc ∏ τ, max 1 (UnitaryVolumeMass.absMinor D Z₂ I J τ)⁻¹ ≤ ∏ τ, (Y * max 1 ‖embS D τ (Z₂.submatrix I J).det‖⁻¹) := by
          refine Finset.prod_le_prod (fun τ _ => le_trans zero_le_one (le_max_left _ _)) (fun τ _ => ?_)
          simp only [UnitaryVolumeMass.absMinor]
          rw [mul_inv, mul_comm]
          refine le_trans (max_mul_le ((one_le_inv₀ hR0).mpr hR1)) ?_
          exact mul_le_mul_of_nonneg_right hRinv (le_trans zero_le_one (le_max_left _ _))
      _ = Y ^ D.R.f * ∏ τ, max 1 ‖embS D τ (Z₂.submatrix I J).det‖⁻¹ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
      _ ≤ Y ^ D.R.f * (c ^ D.R.f * QQ D Z ^ 2) :=
          mul_le_mul_of_nonneg_left ((PP_inv_le D hμ).trans hPPμ) (by positivity)
      _ = (Y * c) ^ D.R.f * QQ D Z ^ 2 := by rw [mul_pow]; ring
end GlobalTheory.GramHeight

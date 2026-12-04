-- Prove2me | solution 1 for ProductIntervalSplit.CompanionTheory.Member.harishChandraSeriesWeight_squarefree_label_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:52:36.529514+00:00
-- url     : https://prove2.me/submissions/7176210a-c1cd-4234-8098-a57b7d6c75fb

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_f5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansion
import Definitions.hex_84.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTraceIdempotentAndIrreducibleDegree
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvari
import Definitions.hex_70.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListDegree
import Definitions.hex_c6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMul
import Definitions.hex_0f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionCuspidalGreenDegreeEqOne
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_01.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesWeightSquarefreeLabelGelfandG
import Theorems.hex_b8.hex_4a.Thm_ProductIntervalSplit_CompanionTheory_Member_UnipotentCardinalityCoefficients_eU_coeff_one
import Theorems.hex_85.hex_61.Thm_ProductIntervalSplit_CompanionTheory_Member_UnipotentCardinalityCoefficients_isChar_of_irr
import Theorems.hex_a0.hex_2b.Thm_ProductIntervalSplit_CompanionTheory_Member_UnipotentCardinalityCoefficients_wh_hcL
import Theorems.hex_f3.hex_49.Thm_ProductIntervalSplit_CompanionTheory_Member_UnipotentCardinalityCoefficients_prod_Icc_ne
import Theorems.hex_dc.hex_bf.Thm_ProductIntervalSplit_CompanionTheory_Member_UnipotentCardinalityCoefficients_card_Gn
import Theorems.hex_66.hex_f2.Thm_ProductIntervalSplit_CompanionTheory_Member_UnipotentCardinalityCoefficients_list_prod_split
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_74.hex_b2.Thm_GlobalTheory_GLm_MirStep_E_coe
import Theorems.hex_cf.hex_a9.Thm_GlobalTheory_GLm_ProdChar_isChar_of_irr
import Theorems.hex_9e.hex_ff.Thm_GlobalTheory_GLq_GGDeg_card_Gn
import Theorems.hex_15.hex_c1.Thm_GlobalTheory_GLq_HcDeg_hc_degree
import Theorems.hex_6e.hex_c1.Thm_GlobalTheory_GLq_Label_label_main
import Theorems.hex_ff.hex_fc.Thm_GlobalTheory_GLq_green_deg_ne_zero
import Theorems.hex_b8.hex_f8.Thm_GlobalTheory_GLq_trIdem
import Theorems.hex_72.hex_43.Thm_GlobalTheory_GLq_wh_cusp_eq_one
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.GLm.MirStep.E_coe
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
namespace ProductIntervalSplit
section
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
namespace CompanionTheory.Member.UnipotentCardinalityCoefficients
variable {g : ℕ} [Fact g.Prime]
private theorem prod_pow_natDegree_sub_one_cast_eq (Q : List ((ZMod g)[X] × Pc g))
    (hQ : ∀ q ∈ Q, q.1.natDegree = q.2.1) :
    ((((Q.map Prod.fst).map fun P => (g : ℝ) ^ P.natDegree - 1).prod : ℝ) : ℂ) =
      ((Q.map Prod.snd).map fun p => (g : ℂ) ^ p.1 - 1).prod := by
  induction Q with
  | nil => simp
  | cons q Q ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Complex.ofReal_mul, ih fun r hr => hQ r (List.mem_cons.2 (Or.inr hr)),
      hQ q (List.mem_cons.2 (Or.inl rfl))]
    push_cast
    ring
end CompanionTheory.Member.UnipotentCardinalityCoefficients
end
end ProductIntervalSplit
section
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
end
end

set_option autoImplicit false
open ProductIntervalSplit
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open CompanionTheory.Member.UnipotentCardinalityCoefficients
namespace ProductIntervalSplit
namespace CompanionTheory.Member
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (L : LabelDatum g), 5 ≤ g → Green → ∀ (ψ : AddChar (ZMod g) ℂ), ψ ≠ 1 → ∀ (n : ℕ) (f : (ZMod g)[X]), f.Monic → f.natDegree = n → f.coeff 0 ≠ 0 → Squarefree f → wtC L (eU g n ψ) f = 1 / ((UniqueFactorizationMonoid.normalizedFactors f).map (fun P => (g : ℝ) ^ P.natDegree - 1)).prod := by
  intro g _ L hg hG ψ hψ n f hm hn h0 hs
  obtain ⟨Q, hQ, hfac, hdeg, hset⟩ := (GlobalTheory.GLq.Label.label_main g L hg hG n).2.2 f hm hn h0 hs
  subst hdeg
  set C := hcL (Q.map Prod.snd) (degL (Q.map Prod.snd)) with hC
  have hcusp : ∀ c ∈ Q.map Prod.snd,
      IsCusp c.2 ∧ c.2 1 = ∏ i ∈ Finset.Ico 1 c.1, ((g : ℂ) ^ i - 1) := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
    exact ⟨(hQ q hq).1.2.1, (hQ q hq).2⟩
  have hwh : wh ψ C = 1 := wh_hcL ψ hψ _ fun c hc =>
    ⟨isChar_of_irr (hcusp c hc).1.2.1,
      GlobalTheory.GLq.wh_cusp_eq_one g ψ hψ c.1 c.2 (hcusp c hc).1 (hcusp c hc).2⟩
  have hser : eSerC L (degL (Q.map Prod.snd)) f = zOf C := by
    unfold eSerC
    rw [hset, finsum_mem_singleton]
  have hcoef : (eU g _ ψ * zOf C).coeff 1 = C 1 / (Fintype.card (Gn g (degL (Q.map Prod.snd))) : ℂ) * wh ψ C :=
    (GlobalTheory.GLq.trIdem (Gn g _) (eU g _ ψ) C).2.2
  have hdeg1 := GlobalTheory.GLq.HcDeg.hc_degree g (Q.map Prod.snd) _ rfl
  rw [list_prod_split _ fun c hc => ⟨(hcusp c hc).1.1, (hcusp c hc).2⟩] at hdeg1
  have hA : ((Q.map Prod.snd).map fun p => p.2 1).prod ≠ 0 := by
    refine List.prod_ne_zero ?_
    intro h0'
    obtain ⟨c, hc, hc0⟩ := List.mem_map.1 h0'
    rw [(hcusp c hc).2] at hc0
    exact GlobalTheory.GLq.green_deg_ne_zero (g := g) c.1 hc0
  have hI : ∏ i ∈ Finset.Icc 1 (degL (Q.map Prod.snd)), ((g : ℂ) ^ i - 1) ≠ 0 := prod_Icc_ne _
  have hBR := prod_pow_natDegree_sub_one_cast_eq Q fun q hq => (hQ q hq).1.1.2.2.2
  set B := ((Q.map Prod.snd).map fun p => (g : ℂ) ^ p.1 - 1).prod with hBdef
  have hB : B ≠ 0 := by
    intro h
    rw [h, mul_zero, mul_zero] at hdeg1
    exact mul_ne_zero hI hA hdeg1.symm
  have hC1 : C 1 = (∏ i ∈ Finset.Icc 1 (degL (Q.map Prod.snd)), ((g : ℂ) ^ i - 1)) / B := by
    rw [eq_div_iff hB]
    apply mul_right_cancel₀ hA
    linear_combination hdeg1
  unfold wtC
  rw [hser, hcoef, hwh, eU_coeff_one, card_Gn, hC1, ← hBR, ← hfac, Multiset.map_coe, Multiset.prod_coe]
  set R := ((Q.map Prod.fst).map fun P => (g : ℝ) ^ P.natDegree - 1).prod with hRdef
  have hR : R ≠ 0 := by
    intro h
    apply hB
    rw [← hBR, h, Complex.ofReal_zero]
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : g.Prime).ne_zero
  set k := degL (Q.map Prod.snd) * (degL (Q.map Prod.snd) - 1) / 2
  have key : (∏ i ∈ Finset.Icc 1 (degL (Q.map Prod.snd)), ((g : ℂ) ^ i - 1)) / (R : ℂ) /
      ((g : ℂ) ^ k * ∏ i ∈ Finset.Icc 1 (degL (Q.map Prod.snd)), ((g : ℂ) ^ i - 1)) * 1 =
        ((1 / ((g : ℝ) ^ k * R) : ℝ) : ℂ) := by
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
    have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg0
    push_cast
    field_simp
  have key2 : ((g : ℂ) ^ k)⁻¹ = ((((g : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [key, key2, Complex.ofReal_re, Complex.ofReal_re]
  field_simp
end CompanionTheory.Member
end ProductIntervalSplit

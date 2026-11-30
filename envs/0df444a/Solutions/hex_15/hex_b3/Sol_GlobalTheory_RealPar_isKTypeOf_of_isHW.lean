-- Prove2me | solution 1 for GlobalTheory.RealPar.isKTypeOf_of_isHW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:12:33.981123+00:00
-- url     : https://prove2.me/submissions/a23aceaa-0481-49f4-8fa6-fd18f4e37b41

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_15.hex_af.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsGoodFamily
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_ed.hex_66.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TorusWeightVectorIffCartanWeightVectorStatement
import Definitions.hex_2d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLieStatement
import Definitions.hex_bb.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDimStatement
import Definitions.hex_c5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelowStatement
import Definitions.hex_df.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DiscreteSeriesCoverIrreducibleUnitaryStatement
import Definitions.hex_6d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrableStatement
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_9c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroupStatement
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Theorems.hex_0d.hex_1b.Thm_GlobalTheory_RealPar_mem_hwSub
import Theorems.hex_1a.hex_54.Thm_GlobalTheory_RealPar_isKC_Eab
import Theorems.hex_68.hex_75.Thm_GlobalTheory_RealPar_root_apply
import Theorems.hex_f1.hex_58.Thm_GlobalTheory_RealPar_comap_kstable
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_RealPar_kstable_orthogonal
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e9.hex_45.Thm_GlobalTheory_RealPar_BlockOrd_posC_iff
import Theorems.hex_76.hex_72.Thm_GlobalTheory_RealPar_BlockOrd_sameBlock_iff
import Theorems.hex_28.hex_02.Thm_GlobalTheory_RealPar_HwGen_isKC_Eab
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_T_highestWeight_generated_weights_below
import Theorems.hex_23.hex_d9.Thm_GlobalTheory_T_isKStableOn_of_lieStable_finiteDim
import Theorems.hex_2c.hex_b8.Thm_GlobalTheory_T_torusWeightVector_iff_cartanWeightVector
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters Matrix MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.RealPar
variable {p q n : ℕ} {e : Ix p q ≃ Fin n} {ε : Fin n → Bool}
variable {T : GrpData p q} (R : DSRep T) {σ : Matrix (Fin n) (Fin n) ℂ → (R.U.H →L[ℂ] R.U.H)}
namespace GlobalTheory.RealPar
theorem _root_.solution (h : BlockOrd e ε) (hσ : Factors R.U e σ) (μ : Ix p q → ℚ)
    (hv : ∃ v, Formalism.BasicNotions.TH.IsHW R.HK.act μ v) : ∃ S, IsKTypeOf ε σ (fun i => (μ (e.symm i) : ℝ)) S := by
  classical
  let G : Submodule ℂ R.HK.V → Prop := fun W =>
    FiniteDimensional ℂ W ∧ KStable R.HK.act W ∧ ∃ v ∈ W, Formalism.BasicNotions.TH.IsHW R.HK.act μ v
  have hex : ∃ m, ∃ W, G W ∧ Module.finrank ℂ W = m := by
    obtain ⟨v, hv⟩ := hv
    obtain ⟨W, a, b, c⟩ := R.HK.kfin v
    exact ⟨_, W, ⟨a, c, v, b, hv⟩, rfl⟩
  obtain ⟨W, ⟨hf, hK, v, hvW, hv⟩, hW⟩ := Nat.find_spec hex
  have hmin : ∀ W', W' ≤ W → KStable R.HK.act W' → ∀ v' ∈ W', Formalism.BasicNotions.TH.IsHW R.HK.act μ v' → W' = W := by
    intro W' h1 h2 v' h3 h4
    refine Submodule.eq_of_le_of_finrank_le h1 ?_
    rw [hW]
    exact Nat.find_min' hex ⟨W', ⟨Submodule.finiteDimensional_of_le h1, h2, v', h3, h4⟩, rfl⟩
  have hSK := GlobalTheory.T.isKStableOn_of_lieStable_finiteDim p q n e ε T R σ h hσ W hf hK
  obtain ⟨hw1, hw2⟩ := (mem_hwSub _ _ _).1 hv.2
  have hle : ∀ S' : Submodule ℂ R.U.H, S' ≤ W.map R.ι → S'.comap R.ι ≤ W := fun S' h' =>
    (Submodule.comap_mono h').trans (Submodule.comap_map_eq_of_injective R.ι_inj W).le
  refine ⟨W.map R.ι, inferInstance, hSK, fun S' h1 h2 => ?_, ⟨R.ι v, ⟨v, hvW, rfl⟩,
    fun h0 => hv.1 (R.ι_inj (by rw [h0, map_zero])), ?_⟩, ?_⟩
  · have f1 : FiniteDimensional ℂ S' := Submodule.finiteDimensional_of_le h1
    have f2 : FiniteDimensional ℂ (S'ᗮ ⊓ W.map R.ι : Submodule ℂ R.U.H) := Submodule.finiteDimensional_of_le inf_le_right
    have k2 : IsKStableOn ε σ (S'ᗮ ⊓ W.map R.ι) := fun k hk x hx =>
      ⟨kstable_orthogonal R h hσ h2 k hk x hx.1, hSK k hk x hx.2⟩
    obtain ⟨-, a1, a2⟩ := comap_kstable R h hσ f1 h2
    obtain ⟨-, b1, b2⟩ := comap_kstable R h hσ f2 k2
    obtain ⟨y, hy, z, hz, hyz⟩ := S'.exists_add_mem_mem_orthogonal (R.ι v)
    have hz' : z ∈ W.map R.ι := by
      rw [← sub_eq_iff_eq_add'.2 hyz]
      exact Submodule.sub_mem _ ⟨v, hvW, rfl⟩ (h1 hy)
    obtain ⟨y, -, rfl⟩ := h1 hy
    obtain ⟨z, hzW, rfl⟩ := id hz'
    have hv' : v = y + z := R.ι_inj (by rw [hyz, map_add])
    have split : ∀ X, IsKC X → ∀ c : ℂ, R.HK.act X v = c • v → R.HK.act X y = c • y ∧ R.HK.act X z = c • z := by
      intro X hX c hc
      have m1 : R.HK.act X y - c • y ∈ S'.comap R.ι := Submodule.sub_mem _ (a2 X hX y hy) (Submodule.smul_mem _ _ hy)
      have m2 : R.HK.act X z - c • z ∈ (S'ᗮ ⊓ W.map R.ι).comap R.ι :=
        Submodule.sub_mem _ (b2 X hX z ⟨hz, hz'⟩) (Submodule.smul_mem _ _ ⟨hz, hz'⟩)
      have e0 : R.HK.act X y - c • y = -(R.HK.act X z - c • z) := by
        rw [hv', map_add, smul_add] at hc
        rw [eq_neg_iff_add_eq_zero, sub_add_sub_comm, hc, sub_self]
      have m3 : R.ι (R.HK.act X y - c • y) ∈ S' ⊓ S'ᗮ := ⟨m1, by rw [e0, map_neg]; exact Submodule.neg_mem _ m2.1⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at m3
      have m4 : R.HK.act X y - c • y = 0 := R.ι_inj (by rw [m3, map_zero])
      exact ⟨sub_eq_zero.1 m4, sub_eq_zero.1 (neg_eq_zero.1 (e0.symm.trans m4))⟩
    have s1 := fun a => split _ (isKC_Eab ((h.sameBlock_iff a a).2 rfl)) _ (hw1 a)
    have s2 := fun a b hab => split _ (isKC_Eab ((h.sameBlock_iff a b).2 ((h.posC_iff a b).1 hab).2)) 0
      (by rw [zero_smul]; exact hw2 a b hab)
    by_cases hy0 : y = 0
    · left
      have hz0 : z ≠ 0 := fun h0 => hv.1 (by rw [hv', hy0, h0, add_zero])
      have := hmin _ (hle _ inf_le_right) b2 z ⟨hz, hz'⟩
        ⟨hz0, (mem_hwSub _ _ _).2 ⟨fun a => (s1 a).2, fun a b hab => by simpa using (s2 a b hab).2⟩⟩
      rw [this] at b1
      rw [← S'.inf_orthogonal_eq_bot]
      exact le_antisymm (le_inf le_rfl (h1.trans (b1.le.trans inf_le_left))) inf_le_left
    · right
      have := hmin _ (hle _ h1) a2 y hy
        ⟨hy0, (mem_hwSub _ _ _).2 ⟨fun a => (s1 a).1, fun a b hab => by simpa using (s2 a b hab).1⟩⟩
      rw [← this, a1]
  · exact (GlobalTheory.T.torusWeightVector_iff_cartanWeightVector p q n e ε T R σ h hσ _ v).2 fun a => by simpa using hw1 a
  · obtain ⟨W0, c1, c2, c3, c4⟩ := GlobalTheory.T.highestWeight_generated_weights_below p q R.HK.V R.HK.act R.HK.lie μ v hv
    have := hmin W0 (c3 W hvW hK) c2 v c1 hv
    subst this
    rintro ν _ ⟨w, hw, rfl⟩ hw0 hwt
    obtain ⟨c, d1, d2⟩ := c4 (fun a => ν (e a)) w hw (fun h0 => hw0 (by rw [h0, map_zero]))
      ((GlobalTheory.T.torusWeightVector_iff_cartanWeightVector p q n e ε T R σ h hσ _ w).1 hwt)
    refine ⟨fun i j => c (e.symm i) (e.symm j), fun i j hij => by simpa using (h.posC_iff _ _).1 (d1 _ _ hij), ?_⟩
    funext i
    obtain ⟨x, rfl⟩ := e.surjective i
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply, d2]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, root_apply]
end GlobalTheory.RealPar

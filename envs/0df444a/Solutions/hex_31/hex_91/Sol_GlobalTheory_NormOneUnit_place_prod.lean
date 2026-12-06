-- Prove2me | solution 1 for GlobalTheory.NormOneUnit.place_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:44:40.829265+00:00
-- url     : https://prove2.me/submissions/0d6c822d-b653-47bb-992d-bc2acb0a28c5

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Theorems.hex_9f.hex_fc.Thm_GlobalTheory_NormOneUnit_locK_unr
import Theorems.hex_25.hex_44.Thm_GlobalTheory_NormOneUnit_under_eq_iff
import Theorems.hex_db.hex_33.Thm_GlobalTheory_NormOneUnit_valuation_up
import Theorems.hex_b1.hex_21.Thm_GlobalTheory_NormOneUnit_split_prod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_CharVal_valuation_conjP
import Theorems.hex_58.hex_23.Thm_GlobalTheory_HeckeProduct_locK_unr
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_ae.hex_2b.Thm_GlobalTheory_Mem_Chr_CharModel_locK_unr
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_ba.hex_c4.Thm_GlobalTheory_MuConj_valuation_up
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
import Theorems.hex_b1.hex_e0.Thm_P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651
import Theorems.hex_ac.hex_08.Thm_P2M_GlobalTheory_CharVal_conjP_conjP__30e8d6e9d4f6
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
open GlobalTheory GlobalTheory.NormOneUnit
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {F : Type} [Field F] [NumberField F] [Algebra F E]
open Classical
namespace GlobalTheory.NormOneUnit
theorem _root_.solution (hF : ∀ x : F, star (algebraMap F E x) = algebraMap F E x) (hr : Module.finrank F E = 2)
    (hc : ∃ a : E, star a ≠ a) (hu : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal.ramificationIdxIn (𝓞 E) = 1)
    {χ : HChar E} (hχ : χ.TrivOn F) (ht : ∀ P, χ.TameAt P) {T : Finset (HeightOneSpectrum (𝓞 E))}
    (hT : ∀ P ∈ T, conjPrime₂ P ∉ T) (hun : ∀ P, P ∉ T → conjPrime₂ P ∉ T → χ.UnrAt P) {x z : Eˣ} (hxz : (x : E) = z * star (x : E))
    (hz : ∀ P : HeightOneSpectrum (𝓞 E), P.valuation E (z : E) = 1) (v : HeightOneSpectrum (𝓞 F)) :
    ∏ P ∈ aboveF (L := E) F v, χ.locK P x = ∏ P ∈ T with P.under (𝓞 F) = v, χ.locK P z := by
  classical
  have hvc : ∀ (W : HeightOneSpectrum (𝓞 E)) (t : E), (conjPrime₂ W).valuation E t = W.valuation E (star t) :=
    fun W t => valuation_conjP W t
  have hcc : ∀ W : HeightOneSpectrum (𝓞 E), conjPrime₂ (conjPrime₂ W) = W := fun W => conjP_conjP' W
  have hund : ∀ W : HeightOneSpectrum (𝓞 E), (conjPrime₂ W).under (𝓞 F) = W.under (𝓞 F) :=
    fun W => (under_eq_iff hF hr ‹∃ a : E, star a ≠ a› W (conjPrime₂ W)).mpr (Or.inr rfl)
  have habv : ∀ W : HeightOneSpectrum (𝓞 E), aboveF (L := E) F (W.under (𝓞 F)) = {W, conjPrime₂ W} := by
    intro W; ext R
    simp only [aboveF, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton]
    exact under_eq_iff hF hr ‹∃ a : E, star a ≠ a› W R
  have hxstar : ∀ W : HeightOneSpectrum (𝓞 E), (conjPrime₂ W).valuation E (x : E) = W.valuation E (x : E) := by
    intro W
    rw [hvc]
    conv_rhs => rw [hxz, map_mul, hz W, one_mul]

  have Hsh : ∀ W : HeightOneSpectrum (𝓞 E), ∃ pu : Eˣ, ∃ m : ℤ,
      W.valuation E ((x * pu ^ m : Eˣ) : E) = 1 ∧ (conjPrime₂ W).valuation E ((x * pu ^ m : Eˣ) : E) = 1 ∧
      ((x * pu ^ m : Eˣ) : E) = z * star ((x * pu ^ m : Eˣ) : E) ∧
      ∏ R ∈ ({W, conjPrime₂ W} : Finset (HeightOneSpectrum (𝓞 E))), χ.locK R pu = 1 := by
    intro W
    obtain ⟨π, hπ⟩ := (W.under (𝓞 F)).valuation_exists_uniformizer F
    have hπ0 : π ≠ 0 := by
      rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
    have hp0 : algebraMap F E π ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap F E).injective]; exact hπ0
    obtain ⟨pu, hpu⟩ : ∃ pu : Eˣ, (pu : E) = algebraMap F E π := ⟨Units.mk0 _ hp0, rfl⟩
    have hpQ : W.valuation E (algebraMap F E π) = WithZero.exp (-1 : ℤ) := by
      rw [valuation_up hr hu]; exact hπ
    have hpQ' : (conjPrime₂ W).valuation E (algebraMap F E π) = WithZero.exp (-1 : ℤ) := by
      rw [valuation_up hr hu, hund]; exact hπ
    have hx0 : W.valuation E (x : E) ≠ 0 := (Valuation.ne_zero_iff _).mpr x.ne_zero
    obtain ⟨m, hm⟩ : ∃ m : ℤ, W.valuation E (x : E) = WithZero.exp m := ⟨_, (WithZero.exp_log hx0).symm⟩
    have hcalc : WithZero.exp m * WithZero.exp (-1 : ℤ) ^ m = 1 := by
      rw [← WithZero.exp_zsmul, ← WithZero.exp_add, smul_eq_mul, mul_neg_one, add_neg_cancel, WithZero.exp_zero]
    refine ⟨pu, m, ?_, ?_, ?_, ?_⟩
    · rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hpu, hpQ, hm]; exact hcalc
    · rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hpu, hpQ', hxstar, hm]; exact hcalc
    · rw [Units.val_mul, Units.val_zpow_eq_zpow_val, hpu, star_mul, star_zpow₀, hF]
      conv_lhs => rw [hxz]
      ring
    · have htriv : (∏ R ∈ aboveF (L := E) F (W.under (𝓞 F)), (χ.locK R).comp (upF F)) (Units.mk0 π hπ0) = 1 :=
        hχ.1 (W.under (𝓞 F)) (Units.mk0 π hπ0)
      have hup : upF F (Units.mk0 π hπ0) = pu := by
        ext; simp [upF, hpu]
      rw [MonoidHom.finsetProd_apply, habv W] at htriv
      simpa only [MonoidHom.comp_apply, hup] using htriv
  have Hcore : ∀ W : HeightOneSpectrum (𝓞 E), W ≠ conjPrime₂ W → χ.locK W x * χ.locK (conjPrime₂ W) x = χ.locK W z := by
    intro W hQ
    obtain ⟨pu, m, h1, h2, h3, h4⟩ := Hsh W
    have hs := split_prod hF hr ‹∃ a : E, star a ≠ a› hχ ht hQ h3 h1 h2
    rw [Finset.prod_pair hQ] at h4
    rw [map_mul, map_mul, map_zpow, map_zpow, mul_mul_mul_comm, ← mul_zpow, h4, one_zpow, mul_one] at hs
    exact hs
  by_cases hv : ∃ W : HeightOneSpectrum (𝓞 E), W.under (𝓞 F) = v
  swap
  · push Not at hv
    have h1 : aboveF (L := E) F v = ∅ := by
      ext R
      simp only [aboveF, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
      exact hv R
    rw [h1, Finset.prod_empty, Finset.filter_false_of_mem (fun R _ => hv R), Finset.prod_empty]
  obtain ⟨W, rfl⟩ := hv
  rw [habv W]
  by_cases hQ : W = conjPrime₂ W
  · have hQT : W ∉ T := fun h => hT W h (hQ ▸ h)
    rw [Finset.filter_false_of_mem (fun R hR hRu => by
      rcases (under_eq_iff hF hr ‹∃ a : E, star a ≠ a› W R).mp hRu with rfl | rfl
      · exact hQT hR
      · exact hQT (hQ ▸ hR)), Finset.prod_empty]
    rw [← hQ, Finset.insert_eq_of_mem (Finset.mem_singleton_self W), Finset.prod_singleton]
    obtain ⟨pu, m, h1, -, -, h4⟩ := Hsh W
    rw [← hQ, Finset.insert_eq_of_mem (Finset.mem_singleton_self W), Finset.prod_singleton] at h4
    have hunr : χ.UnrAt W := hun W hQT (hQ ▸ hQT)
    have hx1 := locK_unr hunr h1
    rw [map_mul, map_zpow, h4, one_zpow, mul_one] at hx1
    exact hx1
  · rw [Finset.prod_pair hQ]
    by_cases hQT : W ∈ T
    · have hf : T.filter (fun R => R.under (𝓞 F) = W.under (𝓞 F)) = {W} := by
        ext R
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hR, hRu⟩
          rcases (under_eq_iff hF hr ‹∃ a : E, star a ≠ a› W R).mp hRu with rfl | rfl
          · rfl
          · exact absurd hR (hT W hQT)
        · rintro rfl; exact ⟨hQT, rfl⟩
      rw [hf, Finset.prod_singleton]
      exact Hcore W hQ
    by_cases hQT' : conjPrime₂ W ∈ T
    · have hf : T.filter (fun R => R.under (𝓞 F) = W.under (𝓞 F)) = {conjPrime₂ W} := by
        ext R
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hR, hRu⟩
          rcases (under_eq_iff hF hr ‹∃ a : E, star a ≠ a› W R).mp hRu with rfl | rfl
          · exact absurd hR hQT
          · rfl
        · rintro rfl; exact ⟨hQT', hund W⟩
      rw [hf, Finset.prod_singleton, mul_comm]
      have hne : conjPrime₂ W ≠ conjPrime₂ (conjPrime₂ W) := by
        rw [hcc]; exact fun h => hQ h.symm
      have := Hcore (conjPrime₂ W) hne
      rw [hcc] at this
      exact this
    · rw [Finset.filter_false_of_mem (fun R hR hRu => by
        rcases (under_eq_iff hF hr ‹∃ a : E, star a ≠ a› W R).mp hRu with rfl | rfl
        · exact hQT hR
        · exact hQT' hR), Finset.prod_empty, Hcore W hQ]
      exact locK_unr (hun W hQT hQT') (hz W)
end GlobalTheory.NormOneUnit

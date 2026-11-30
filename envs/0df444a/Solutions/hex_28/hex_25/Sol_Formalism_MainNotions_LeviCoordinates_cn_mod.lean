-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:38.673134+00:00
-- url     : https://prove2.me/submissions/20a1704e-a9da-4d72-9d64-b5619fea994c

import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
import Definitions.hex_f3.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDAll
import Definitions.hex_e3.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_NearCountOfLayers
import Definitions.hex_b1.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_TheoremCountStatementOfGeometry
import Theorems.hex_ec.hex_6a.Thm_Formalism_MainNotions_LeviCoordinates_cn_probMod_mono
import Theorems.hex_9c.hex_1c.Thm_Formalism_MainNotions_LeviCoordinates_cn_nearStep_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_9e.hex_46.Thm_Formalism_MainNotions_BridgeLemma_CData_Ds_nonneg
import Theorems.hex_01.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_CData_qq_spec
import Theorems.hex_a9.hex_fc.Thm_Formalism_MainNotions_BridgeLemma_CData_vol_eq
import Theorems.hex_73.hex_af.Thm_Formalism_MainNotions_BridgeLemma_cartan_distance_eq_zero_of_definite
import Theorems.hex_ea.hex_f6.Thm_Formalism_MainNotions_BridgeLemma_epsilon_small_bounds
import Theorems.hex_97.hex_c0.Thm_Formalism_MainNotions_BridgeLemma_one_le_autInst_f
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_09.hex_dd.Thm_Formalism_MainNotions_LeviCoordinates_CSize_measurableSet_Mod
import Theorems.hex_30.hex_83.Thm_Formalism_MainNotions_LeviCoordinates_CSize_nearCount_of_layers
import Theorems.hex_89.hex_b3.Thm_Formalism_MainNotions_LeviCoordinates_cn_near
import Theorems.hex_62.hex_3e.Thm_Formalism_MainNotions_LeviCoordinates_cn_nearS_le
import Theorems.hex_33.hex_dd.Thm_Formalism_MainNotions_LeviCoordinates_cn_prob
import Theorems.hex_8b.hex_76.Thm_Formalism_MainNotions_LeviCoordinates_cnd_deep_zero
import Theorems.hex_ac.hex_98.Thm_Formalism_MainNotions_LeviCoordinates_cnd_far_deep
import Theorems.hex_8c.hex_72.Thm_Formalism_MainNotions_LeviCoordinates_cnd_far_zero
import Theorems.hex_6a.hex_6b.Thm_Formalism_MainNotions_LeviCoordinates_cnd_tauS_le_half
import Theorems.hex_98.hex_59.Thm_Formalism_MainNotions_LeviCoordinates_cnd_two_le_Y
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution : ∃ c₁ cb : ℝ, 0 < c₁ ∧ 0 < cb ∧ ∀ Cd Cq : ℝ, 1 ≤ Cd → 0 ≤ Cq → 16 * Cq ≤ Cd → ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ Cv Cres A : ℝ, 1 ≤ Cv → 1 ≤ A →
    ∃ n₁ : ℕ, ∀ (X : CData) (n₀ : ℕ) (C cε : ℝ), n₁ ≤ n₀ → 0 < cε → cε ≤ 1 / 90000 → X.HypC n₀ A C cb → X.FinVol →
      GeoC X Cres cε Cv Cd Cq →
      ∃ Mod : Set X.I.GA, MeasurableSet Mod ∧ X.ProbMod c₁ Mod ∧
        X.NearStep (Formalism.HermitianLatticeCounting.S7.epsN cε X.I.n X.I.f) c₁ 1 Mod ∧
        X.FarCount (X.Acnt C₁) (2 * (X.I.n : ℝ) ^ 2) Mod ∧ X.DeepInt (1 + 1) Mod := by
  obtain ⟨cp, hcp, hprob⟩ := cn_prob
  obtain ⟨cb, cn, hcb, hcn, hnear⟩ := cn_near
  refine ⟨min cp cn, cb, lt_min hcp hcn, hcb, fun Cd Cq hCd hCq hCC => ?_⟩
  obtain ⟨C₁, hC₁, hdeep⟩ := cnd_far_deep Cd Cq hCd hCq hCC
  refine ⟨C₁, hC₁, fun Cv Cres A hCv hA => ?_⟩
  obtain ⟨np, hprob⟩ := hprob Cv Cres hCv
  obtain ⟨nn, hnear⟩ := hnear Cv Cres A C₁ hCv hA hC₁
  refine ⟨max (max np nn) 1, fun X n₀ C cε hn hcε hcε2 hXC hV hG => ?_⟩
  obtain ⟨hR, S, volK, hS, hD, hK, hNL, hPk, hDp⟩ := hG
  have hN := S.nearCount_of_layers (by positivity) hNL
  have hX := hXC.1
  have hn₀ : 1 ≤ n₀ := le_trans (le_max_right _ _) hn
  have hnX : n₀ ≤ X.I.n := hX.1.1
  have hn1 : 1 ≤ X.I.n := le_trans hn₀ hnX
  have hp : X.I.IsPosType X.e := hX.1.2.2.2.2.2.2.1.2.2.2.1
  obtain ⟨hq, -⟩ := X.qq_spec hX
  by_cases hq0 : X.qq = 0
  · have hI0 : ∀ x, x ∈ S.I0 := fun x => by
      rcases hS.2.2.2.1 x with h | ⟨J, h1, h2, -⟩
      · exact h
      · omega
    have hε := (epsilon_small_bounds hcε (by linarith) hn1 (one_le_autInst_f X.I)).1
    have hd : ∀ x γ v, X.dist x γ v ≤ cn_eps X cε := fun x γ v => by
      unfold CData.dist
      rw [cartan_distance_eq_zero_of_definite (by have := hq v; unfold q0At AutInst.pAt AutInst.qAt at this; rw [hq0] at this; exact this)]
      exact hε.le
    refine ⟨Set.univ, MeasurableSet.univ, ?_, ?_, ?_, cnd_deep_zero X (by norm_num)⟩
    · unfold CData.ProbMod
      rw [X.vol_eq]
      have h1 := Real.exp_pos (-(min cp cn * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ)))
      have h2 : 0 ≤ X.μ.real Set.univ := measureReal_nonneg
      nlinarith
    · unfold CData.NearStep
      have hz : ∀ x, X.nearS (Formalism.HermitianLatticeCounting.S7.epsN cε X.I.n X.I.f) x = 0 := fun x => by
        have := cn_nearS_le X hX (Formalism.HermitianLatticeCounting.S7.epsN cε X.I.n X.I.f) x 0 fun T hT => by
          have : T = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ =>
            (hT γ hγ).2 (hN.1 x (hI0 x) γ (hT γ hγ).1.1 (hT γ hγ).1.2)
          simp [this]
        simpa using this
      simp [hz]
    · refine cnd_far_zero X C₁ hn1 hq0 Set.univ fun x _ γ hne => ?_
      by_contra hγ
      exact hne (hN.1 x (hI0 x) γ hγ (hd x γ))
  · have hq1 : 1 ≤ X.qq := Nat.one_le_iff_ne_zero.2 hq0
    have hY := cnd_two_le_Y X hn₀ hX
    obtain ⟨hfar, hdp⟩ := hdeep C₁ le_rfl X S volK n₀ A hn₀ hX hq1 hV hS hPk (hDp hq1)
    refine ⟨S.Mod C₁, S.measurableSet_Mod hS C₁, ?_, ?_, hfar, hdp _ (by norm_num)⟩
    · exact cn_probMod_mono X (min_le_left _ _) (hprob X S n₀ A C₁
        (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) hnX) hX (cnd_tauS_le_half X hC₁ hq1 hY) hV hS hD
        hK hR)
    · exact cn_nearStep_mono X (X.Ds_nonneg hp) (min_le_right _ _) (hnear X S n₀ C cε
        (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn) hnX) hn₀ hXC hq1 hcε hcε2 hS hD hK hR hN)
end Formalism.MainNotions.LeviCoordinates

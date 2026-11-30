-- Prove2me | solution 1 for GlobalTheory.RowAt.GoodInj.tangent_mm_of_nonDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:21:40.038904+00:00
-- url     : https://prove2.me/submissions/23642fc3-50dd-44b1-848f-87d94a1ed3c5

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_01.hex_92.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesLthPowerOfPderivVanishModMaximalStatement
import Definitions.hex_00.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralSmulCurveCoeffSeriesOfChartHOfLinearLogStatement
import Definitions.hex_34.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupCocycleLthPowerCoboundaryModMaximalStatement
import Definitions.hex_92.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RawChartTangentMaximalIdealOfNonDegenerate
import Theorems.hex_1c.hex_35.Thm_P2M_GlobalTheory_RowAt_GoodInj_mm_sum__4566d779c760
import Theorems.hex_42.hex_54.Thm_GlobalTheory_RowAt_GoodInj_cob_root
import Theorems.hex_43.hex_28.Thm_GlobalTheory_RowAt_GoodInj_additive_low
import Theorems.hex_30.hex_76.Thm_GlobalTheory_RowAt_GoodInj_coord_of_sat
import Theorems.hex_02.hex_1f.Thm_GlobalTheory_RowAt_GoodInj_sg_all
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_03.Thm_Formalism_L2_FormalSeriesBounds_coeff_tyS_of_ne
import Theorems.hex_ac.hex_48.Thm_Formalism_L2_FormalSeriesBounds_coeff_tyS_pow
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_b3.hex_c3.Thm_GlobalTheory_PlaceProj_mm_l_mul
import Theorems.hex_2c.hex_db.Thm_GlobalTheory_PlaceProj_mm_sub
import Theorems.hex_df.hex_88.Thm_GlobalTheory_RowLaw_CvEnd_lg_two
import Theorems.hex_a6.hex_48.Thm_GlobalTheory_RowLaw_CvEnd_ordGe_one_of_const
import Theorems.hex_31.hex_4c.Thm_GlobalTheory_RowLaw_CvEnd_weight_one
import Theorems.hex_fc.hex_35.Thm_GlobalTheory_T_formalGroupCocycle_lthPower_coboundary_mod_maximal
import Theorems.hex_66.hex_73.Thm_GlobalTheory_T_integral_smul_curveCoeffSeriesOfChartH_of_linear_log
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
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
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
noncomputable section
open GlobalTheory GlobalTheory.RowAt GlobalTheory.RowAt.GoodInj
open GlobalTheory.RowLaw.CvEnd GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C}
namespace GlobalTheory.RowAt.GoodInj
theorem _root_.solution : ∀ (C : Type) [Field C] (V : VF C) (d : ℕ) [NeZero d] (I : Fin 2 → Type) [∀ g, Fintype (I g)] (κ : Type) [Fintype κ] (X : RawChart C d I κ), RLaw X V → HasProj X V → NonDeg X V → ∀ H : ∀ g, X.CartHyp V g, RawChart.RankMaximalCondition H := by
  intro C _ V d _ I _ κ _ Y H hP hN Hc _ g a _ w x hx hc0
  obtain ⟨⟨hT, hx0, -⟩, hx1⟩ := hx
  obtain ⟨γ, lam, hγ, hlam, h1, h2⟩ : x ∈ Y.TySet V g := hT
  have hl : 2 ≤ V.l := V.l_prime.two_le
  have hγ0 : ∀ i, PowerSeries.constantCoeff (γ i) = 0 := fun i => (hγ i).1
  have tl : ∀ s : ℕ → C, PowerSeries.coeff V.l (tyS V.l s) = s 1 := fun s => by
    simpa using coeff_tyS_pow hl s 1
  have t1 : ∀ s : ℕ → C, PowerSeries.coeff 1 (tyS V.l s) = s 0 := fun s => by
    simpa using coeff_tyS_pow hl s 0
  have hlow : ∀ i n, 2 ≤ n → n < V.l ^ 2 → PowerSeries.coeff n (alongCv γ (Y.lg i)) = 0 := by
    intro i n hn hn'
    rw [h1, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [PowerSeries.coeff_smul]
    by_cases hs : ∃ s, V.l ^ s = n
    · obtain ⟨s, rfl⟩ := hs
      have hs2 : s < 2 := (Nat.pow_lt_pow_iff_right (by omega)).1 hn'
      have hs0 : s ≠ 0 := by
        rintro rfl
        simp at hn
      have : s = 1 := by omega
      rw [coeff_tyS_pow hl, this, hx1 c, smul_zero]
    · push Not at hs
      rw [coeff_tyS_of_ne _ _ hs, smul_zero]
  have hq : ∀ q : I (1 - g), V.MM ((V.l : C) * PowerSeries.coeff V.l (alongCv γ (Y.sg (Y.u (1 - g) q)))) := by
    intro q
    have e := congrArg (PowerSeries.coeff V.l) (h2 q)
    rw [tl, map_add, map_sub, map_sum, Finset.sum_eq_zero, add_zero] at e
    · have := mm_sub (mm_l_mul ((hlam q).2 V.l)) (hc0 q)
      convert this using 1
      unfold Cart.c0'
      rw [e]
      ring
    · intro c _
      split_ifs
      · rw [PowerSeries.coeff_smul, tl, hx1 c, smul_zero]
      · exact map_zero _
  obtain ⟨hbi, hbd⟩ := GlobalTheory.T.integral_smul_curveCoeffSeriesOfChartH_of_linear_log C V d I κ Y H γ hγ hlow
  obtain ⟨hci, hcb⟩ := GlobalTheory.T.formalGroupCocycle_lthPower_coboundary_mod_maximal C V d I κ Y H γ hγ hlow
  have hcob := cob_root H hci hbi (hbd (sg_all H hP hγ h1 hq)) hcb
  have htan : ∀ i, V.MM (PowerSeries.coeff 1 (γ i)) := by
    by_contra hne
    push Not at hne
    refine hN γ hγ hne (fun i μ hμ0 hμ1 => ?_) hcob
    rw [additive_low H hγ0 hlow i μ]
    · exact mm_zero
    · rw [weight_one, Finsupp.degree_eq_sum, Fin.sum_univ_two]
      nlinarith
  have hco : ∀ i, PowerSeries.coeff 1 (γ i) = ∑ c, w c * Y.u g c i := by
    intro i
    have := lg_two (τ := Unit) (w := fun _ => 1) H (b := γ) hγ0 (fun i => ordGe_one_of_const (hγ0 i)) i
      (Finsupp.single () 1) (by simp [Finsupp.weight_single])
    have e : PowerSeries.coeff 1 (alongCv γ (Y.lg i) - γ i) = 0 := this
    rw [map_sub, sub_eq_zero, h1, map_sum] at e
    rw [← e]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [PowerSeries.coeff_smul, t1, hx0, smul_eq_mul, mul_comm]
    rfl
  obtain ⟨ww, hwi, hw⟩ := H.sat g
  intro c
  rw [← coord_of_sat hw w c]
  refine mm_sum' _ _ fun i _ => ?_
  rw [← hco, mul_comm]
  exact mm_mul (hwi i c) (htan i)
end GlobalTheory.RowAt.GoodInj

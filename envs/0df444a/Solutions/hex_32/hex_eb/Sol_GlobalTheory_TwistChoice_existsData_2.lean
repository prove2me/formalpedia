-- Prove2me | solution 2 for GlobalTheory.TwistChoice.existsData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:12:52.784545+00:00
-- url     : https://prove2.me/submissions/a94dcca3-0f84-4379-b428-2dc227ed07d0

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_b4.hex_68.Thm_GlobalTheory_TwistChoice_exists_inputs
import Theorems.hex_c5.hex_52.Thm_GlobalTheory_TwistChoice_exists_finset_apart
import Theorems.hex_f0.hex_c1.Thm_GlobalTheory_TwistChoice_exists_apart_choice
import Theorems.hex_67.hex_f4.Thm_GlobalTheory_TwistChoice_goodTw_union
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
import Theorems.hex_1b.hex_02.Thm_Formalism_MainNotions_twEps_pos
import Theorems.hex_b5.hex_28.Thm_GlobalTheory_TwistChoice_ReadsAt_inW1
import Theorems.hex_7b.hex_ff.Thm_GlobalTheory_TwistChoice_ReadsAt_overOnePair
import Theorems.hex_ce.hex_6d.Thm_GlobalTheory_TwistChoice_exists_readsAt_of_pair
import Theorems.hex_9a.hex_da.Thm_GlobalTheory_TwistChoice_exists_settings
import Theorems.hex_32.hex_85.Thm_GlobalTheory_TwistChoice_overOnePair_conj
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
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
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
namespace GlobalTheory.TwistChoice
theorem _root_.solution (E : IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ) (hconds : IntegralHeckeForms.aux₃ D (BlochKatoReduction.bk0 D) E N0) (hS : TwistedPairSettingHyps D)
    (hR : FullRank D E) (hT : IntegralHeckeForms.adm7 D E) (hc : TwCoverPair D) (hG : IsGalois ℚ ↥D.LL0) : ExistsData D E N0 := by
  classical
  obtain ⟨S, hI⟩ := exists_inputs E N0 hR hT
  refine ⟨S, fun A => ?_⟩
  rcases isEmpty_or_nonempty (TwPl D) with he | ⟨⟨w₀⟩⟩
  · exact ⟨he.elim, fun _ => true, he.elim, he.elim, he.elim, fun _ => he.elim⟩
  obtain ⟨i₀, -⟩ := exists_readsAt_of_pair hc w₀.2
  obtain ⟨twI, sd, h1, h2⟩ := exists_settings hG hc i₀
  let T : Finset D.ntw.Tw := if h : {w | TwistedAt D w}.Finite then h.toFinset.image twI else ∅
  obtain ⟨f, hf, hf'⟩ := exists_apart_choice (D := D)
    (Z := fun i => Σ (Q : Finset (PlE D.host)) (k : ℕ), D.ntw.RCG i Q →* (D.ntw.Ok i k)ˣ) (fun _ z => z.1)
    (fun i z => D.ntw.NonzeroIndexPlace i → GoodPack ⟨E, N0, S⟩ ⟨i, z⟩ ∧ Disjoint z.1 (A i)) (fun i B => by
      by_cases hi : D.ntw.NonzeroIndexPlace i
      · obtain ⟨B', hB'⟩ := exists_finset_apart B
        obtain ⟨Q, k, ψ, h⟩ := hconds i hi (hS i hi) _ (twEps_pos D i) (hI i hi).1 _ (hI i hi).2 (AvRec D ∪ (A i ∪ B'))
        obtain ⟨h3, h4⟩ := goodTw_union h
        rw [Finset.disjoint_union_right] at h4
        exact ⟨⟨Q, k, ψ⟩, fun _ => ⟨⟨hI i hi, h3⟩, h4.1⟩, hB' Q h4.2⟩
      · exact ⟨⟨∅, 0, 1⟩, fun h => absurd h hi, fun P hP => by simp at hP⟩) T
  have h3 : ∀ w w' : TwPl D, OverOnePair D w.1 w'.1 →
      (⟨twI w'.1, f (twI w'.1)⟩ : TwPack D) = ⟨twI w.1, f (twI w.1)⟩ := fun w w' h =>
    congrArg (fun i => (⟨i, f i⟩ : TwPack D)) (h2 _ _ h)
  have h4 := fun w : TwPl D => hf _ ((h1 w.1 w.2).1.inW1 hG w.2)
  refine ⟨fun w => ⟨twI w.1, f (twI w.1)⟩, sd,
    fun w => ⟨(h1 w.1 w.2).1, h3 w w.conj (overOnePair_conj w.1), (h1 w.1 w.2).2, (h4 w).1⟩, fun w => (h4 w).2, h3,
    fun hfin w w' hne => ?_⟩
  have hT' : ∀ v : TwPl D, twI v.1 ∈ T := fun v => by
    simp only [T, dif_pos hfin]
    exact Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 v.2)
  refine hf' _ (hT' w) _ (hT' w') fun heq => hne ?_
  exact (h1 w.1 w.2).1.overOnePair hG (heq ▸ (h1 w'.1 w'.2).1)
end GlobalTheory.TwistChoice

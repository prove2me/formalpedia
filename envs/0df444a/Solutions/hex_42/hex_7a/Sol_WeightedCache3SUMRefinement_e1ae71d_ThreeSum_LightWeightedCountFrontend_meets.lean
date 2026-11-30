-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedCountFrontend.meets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T11:19:38.873213+00:00
-- url     : https://prove2.me/submissions/85f9aa6b-7e30-4776-9a00-f27820f794d0

import Definitions.hex_65.hex_60.Def_Submission_ThreeSum_ReportingHostRelocation
import Definitions.hex_9b.hex_40.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GroupBankResources
import Definitions.hex_c9.hex_f3.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_WantedRows
import Definitions.hex_14.hex_79.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_CountFrontend
import Theorems.hex_bd.hex_cf.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedCountFrontend_library
import Theorems.hex_48.hex_fd.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedCountFrontend_main
import Theorems.hex_b4.hex_9a.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedCountFrontend_rows
import Theorems.hex_11.hex_b3.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedCountFrontend_row
import Theorems.hex_2b.hex_c8.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedCountFrontend_prepared
import Theorems.hex_c0.hex_4b.Thm_Light_Ends_append
import Theorems.hex_84.hex_c5.Thm_Light_Exec_append
import Theorems.hex_12.hex_bc.Thm_Light_Meets_append
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_f4.hex_86.Thm_Light_powTable_meets
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_db.hex_36.Thm_ThreeSumApsp_AbsLe_append
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
import Definitions.hex_a4.hex_0e.Def_WeightedCache3SUM_Alias_3252ff1ef14149f2
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_db.hex_4d.Def_WeightedCache3SUM_Alias_9a4576158068ee52
import Theorems.hex_d3.hex_b7.Thm_ThreeSum_LightSubsetAddress_powers_of_segment
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Theorems.hex_bf.hex_8a.Thm_ThreeSum_LightSubsetEnumeration_output_length
import Theorems.hex_fe.hex_fa.Thm_ThreeSum_LightSubsetEnumeration_output_zero
import Theorems.hex_00.hex_2d.Thm_ThreeSum_LightTernaryDivide_meets
import Theorems.hex_46.hex_ea.Thm_ThreeSum_LightTernaryEnumeration_meets
import Theorems.hex_95.hex_8f.Thm_ThreeSum_LightTernaryEnumeration_output_length
import Theorems.hex_da.hex_6e.Thm_ThreeSum_LightTernaryEnumeration_output_zero
import Theorems.hex_ac.hex_2a.Thm_ThreeSum_LightTernaryEulerMemo_meets
import Theorems.hex_87.hex_cd.Thm_ThreeSum_LightTernaryEulerRow_meets
import Theorems.hex_09.hex_6f.Thm_ThreeSum_LightTernaryEulerScan_meets
import Theorems.hex_71.hex_a4.Thm_ThreeSum_LightTernaryInversePass_meets
import Theorems.hex_44.hex_d4.Thm_ThreeSum_LightTernaryMetadata_meets
import Theorems.hex_42.hex_50.Thm_ThreeSum_LightTernaryPass_meets
import Theorems.hex_5a.hex_25.Thm_ThreeSum_LightTernaryProduct_meets
import Theorems.hex_ad.hex_e8.Thm_ThreeSum_LightTernaryQueryLookup_meets
import Theorems.hex_4d.hex_ff.Thm_ThreeSum_LightTernaryRankTable_meets
import Theorems.hex_bb.hex_4c.Thm_ThreeSum_LightTernaryRank_meets
import Theorems.hex_f5.hex_9e.Thm_ThreeSum_LightTernaryWeightedSum_sum_zero
import Theorems.hex_64.hex_79.Thm_ThreeSum_ReportingHostRelocation_meets
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_73.hex_bd.Thm_ThreeSum_TernaryAddresses_codes_length
import Theorems.hex_a5.hex_07.Thm_ThreeSum_TernaryBankEnumeration_wordList_length
import Theorems.hex_42.hex_be.Thm_ThreeSum_TernaryBankEnumeration_wordList_sum
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_ed.hex_ce.Thm_ThreeSum_TernaryBank_mem_lowerWords
import Theorems.hex_22.hex_f2.Thm_ThreeSum_TernaryBank_mem_nearWords
import Theorems.hex_40.hex_b8.Thm_ThreeSum_TernaryEnumeration_mem_digits
import Theorems.hex_16.hex_60.Thm_ThreeSum_TernaryFrozenQueryStages_coords_zero
import Theorems.hex_0a.hex_61.Thm_ThreeSum_TernaryFrozenQueryStages_stageValue_zero
import Theorems.hex_3f.hex_0d.Thm_ThreeSum_TernaryNearEnumeration_codes_length
import Theorems.hex_f0.hex_1f.Thm_ThreeSum_TernaryNearEnumeration_mem_digits
import Theorems.hex_cf.hex_40.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightCacheEnumeration_meets
import Theorems.hex_fc.hex_63.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightCacheEnumeration_output_length
import Theorems.hex_47.hex_95.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightCacheEnumeration_output_zero
import Theorems.hex_79.hex_69.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedBankAssembly_meets
import Theorems.hex_09.hex_d9.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedBankAssembly_program_length
import Theorems.hex_55.hex_51.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedBankStages_program_length
import Theorems.hex_00.hex_fd.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedCost_meets
import Theorems.hex_dd.hex_f3.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedEulerMetadata_meets
import Theorems.hex_03.hex_84.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedFrozenQuery_queryTime_zero
import Theorems.hex_c5.hex_e0.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGroupBankStep_meets
import Theorems.hex_54.hex_2b.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGroupedBanks_meets
import Theorems.hex_53.hex_74.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGroupedBanks_program_length
import Theorems.hex_1b.hex_c2.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearDigits_meets
import Theorems.hex_bc.hex_b8.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearEnumerationMain_meets
import Theorems.hex_af.hex_d4.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearEnumeration_branchOutput_length
import Theorems.hex_ee.hex_f2.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearEnumeration_output_length
import Theorems.hex_6f.hex_8e.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearPair_program_length
import Theorems.hex_8b.hex_c3.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearSetup_program_length
import Theorems.hex_7a.hex_58.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearSourceWords_meets
import Theorems.hex_cf.hex_61.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearSource_meets
import Theorems.hex_36.hex_6f.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedPredecessorTable_meets
import Theorems.hex_0e.hex_5a.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedPredecessor_meets
import Theorems.hex_16.hex_f2.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedPreparedState_Plan_snapshot
import Theorems.hex_b5.hex_68.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedPreparedState_Snapshot_meets
import Theorems.hex_ab.hex_c6.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedPreparedWanted_program_length
import Theorems.hex_78.hex_b7.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedWantedQuery_assembled_inverse_bank
import Theorems.hex_90.hex_0e.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedWantedQuery_program_length
import Theorems.hex_9d.hex_75.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedWantedQuery_source_bank_read
import Theorems.hex_ee.hex_13.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedWantedRowDispatch_meets
import Theorems.hex_6d.hex_94.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedWantedRows_program_length
import Theorems.hex_94.hex_07.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedAddresses_codes_length
import Theorems.hex_5b.hex_51.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedBankEnumeration_mem_bank
import Theorems.hex_4e.hex_02.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedBankEnumeration_wordList_cost
import Theorems.hex_9b.hex_c8.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedBankEnumeration_wordList_length
import Theorems.hex_0b.hex_ec.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedBankStageModel_forwardStage_zero
import Theorems.hex_25.hex_81.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedEnumeration_digitCost_one
import Theorems.hex_7b.hex_6f.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedEnumeration_digitCost_two
import Theorems.hex_64.hex_fa.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedEnumeration_digitCost_zero
import Theorems.hex_b1.hex_ee.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedEnumeration_mem_digits
import Theorems.hex_91.hex_6e.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedNearBankEnumeration_mem_nearWords
import Theorems.hex_18.hex_35.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedNearEnumeration_codes_length
import Theorems.hex_82.hex_49.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedNearEnumeration_mem_digits
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.LightSubsetEnumeration.output_length
attribute [local simp] ThreeSum.LightSubsetEnumeration.output_zero
attribute [local simp] ThreeSum.LightTernaryEnumeration.output_length
attribute [local simp] ThreeSum.LightTernaryEnumeration.output_zero
attribute [local simp] ThreeSum.LightTernaryWeightedSum.sum_zero
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.TernaryAddresses.codes_length
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.TernaryBank.mem_lowerWords
attribute [local simp] ThreeSum.TernaryBank.mem_nearWords
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_length
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_sum
attribute [local simp] ThreeSum.TernaryEnumeration.mem_digits
attribute [local simp] ThreeSum.TernaryFrozenQueryStages.coords_zero
attribute [local simp] ThreeSum.TernaryFrozenQueryStages.stageValue_zero
attribute [local simp] ThreeSum.TernaryNearEnumeration.codes_length
attribute [local simp] ThreeSum.TernaryNearEnumeration.mem_digits
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightCacheEnumeration.output_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightCacheEnumeration.output_zero
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedBankAssembly.program_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedBankStages.program_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedFrozenQuery.queryTime_zero
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGroupedBanks.program_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedNearEnumeration.branchOutput_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedNearEnumeration.output_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedNearPair.program_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedNearSetup.program_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedPreparedWanted.program_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedWantedQuery.program_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedWantedRows.program_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedAddresses.codes_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankEnumeration.mem_bank
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankEnumeration.wordList_cost
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankEnumeration.wordList_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankStageModel.forwardStage_zero
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration.digitCost_one
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration.digitCost_two
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration.digitCost_zero
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration.mem_digits
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedNearBankEnumeration.mem_nearWords
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedNearEnumeration.codes_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedNearEnumeration.mem_digits
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedCountFrontend.main
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedCountFrontend.rows
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedCountFrontend.row
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedCountFrontend.prepared
set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum
  WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedCountFrontend
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBank
open ThreeSum.WeightedBankEnumeration (cacheCost)
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages ThreeSum.WeightedBankStageModel
open ThreeSum.LightWeightedNearPair ThreeSum.LightWeightedWantedRowDispatch ThreeSum.LightWeightedPreparedState
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedCountFrontend
theorem _root_.solution {lim : Limits}
    {N bankPowers keyBase groups fsource gsource fbase gbase hbase out caps records count dst d V t : ℕ} (f g : Config)
    (Qstar : TritWord N) (Q : ℕ → TritWord N) (group : ℕ → ℕ) (F G : ℕ → TritWord N → ℤ) (E : Enumeration N f.T f.nb)
    (μ : ℕ → ℤ) (hw : (lim.space : ℤ) ≤ lim.word) (ha : f.bank + f.nb ≤ keyBase)
    (hfs : fsource + groups * f.nb ≤ keyBase) (hgs : gsource + groups * f.nb ≤ keyBase)
    (hmeta : keyBase + 4 * f.nb ≤ bankPowers) (hpows : bankPowers + (2 * N + 1) ≤ fbase)
    (hfg : fbase + groups * ((N + 1) * f.nb) ≤ gbase) (hgh : gbase + groups * ((N + 1) * f.nb) ≤ hbase)
    (hHdst : hbase + groups * ((N + 1) * f.nb) ≤ dst) (hword : ((f.nb + 2 ^ (2 * N + 1) + 16 : ℕ) : ℤ) ≤ lim.word)
    (hNword : 2 * (N : ℤ) + 3 ≤ lim.word) (hgroupsWord : (groups : ℤ) + 1 ≤ lim.word)
    (hcodes : ∀ j < f.nb, μ (f.bank + j) = (address (E.word j) : ℤ))
    (hsourceF : ∀ g < groups, ∀ j < f.nb, μ (fsource + g * f.nb + j) = F g (E.word j))
    (hsourceG : ∀ g < groups, ∀ j < f.nb, μ (gsource + g * f.nb + j) = G g (E.word j))
    (hsorted : ∀ j k, j < k → k < f.nb → address (E.word j) < address (E.word k))
    (hF : ∀ g < groups, ∀ R, |F g R| ≤ (V : ℤ)) (hG : ∀ g < groups, ∀ R, |G g R| ≤ (V : ℤ))
    (hforwardWord : 4 * ((4 ^ N * V : ℕ) : ℤ) + 3 ≤ lim.word)
    (hproductWord : (LightWeightedBankAssembly.valueBound N V : ℤ) ≤ lim.word)
    (hinverseWord : 4 * ((4 ^ N * LightWeightedBankAssembly.valueBound N V : ℕ) : ℤ) + 3 ≤ lim.word) (hL : f.L ≤ 2 * N)
    (hn : f.nb < 2 ^ f.L) (hrecords : records + 3 * count ≤ keyBase) (hdst : dst + count ≤ f.a)
    (hspace : f.a ≤ lim.space) (hreadGroup : ∀ j < count, μ (records + 3 * j + 2) = (group j : ℤ))
    (hreadQ : ∀ j < count, μ (records + 3 * j + 1) = (address (Q j) : ℤ)) (hgroup : ∀ j < count, group j < groups)
    (hRank : ∀ j < count, cacheCost (Q j) = cacheCost Qstar) (hcountWord : (count : ℤ) + 1 ≤ lim.word)
    (hstrideWord : (((N + 1) * f.nb : ℕ) : ℤ) ≤ lim.word) (htailWord : ((N * f.nb : ℕ) : ℤ) ≤ lim.word)
    (hplan :
      ∀ j < count,
        Plan lim out (hbase + group j * ((N + 1) * f.nb)) caps
          (sourceConfig f fbase ((N + 1) * f.nb) (N * f.nb) (group j))
          (sourceConfig g gbase ((N + 1) * f.nb) (N * f.nb) (group j)) (Q j) E (F (group j)) (G (group j)))
    (htime :
      ∀ j < count,
        LightWeightedPreparedWanted.time (sourceConfig f fbase ((N + 1) * f.nb) (N * f.nb) (group j))
            (sourceConfig g gbase ((N + 1) * f.nb) (N * f.nb) (group j)) (Q j) ≤
          t)
    (hd : d + 3 * N + f.L + 16 ≤ lim.depth) :
    Meets lim program 63 d
      (args f g Qstar bankPowers keyBase groups fsource gsource fbase gbase hbase out caps records count dst) μ
      (time groups N f.L f.nb count t)
      (fun _ ν => Kept μ ν keyBase ∧ ∀ j < count, ν (dst + j) = LightWeightedWantedRows.score F G group Q j) :=
  by
  have hbankSpace : hbase + groups * ((N + 1) * f.nb) ≤ lim.space := by omega
  have hpowerSpace : bankPowers + (2 * N + 1) ≤ lim.space := by omega
  have hpowBound : ∀ j ≤ 2 * N + 1, ((2 ^ j : ℕ) : ℤ) ≤ lim.word :=
    by
    intro j hj
    have hle := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj
    have hcast : ((2 ^ j : ℕ) : ℤ) ≤ ((2 ^ (2 * N + 1) : ℕ) : ℤ) := by exact_mod_cast hle
    exact hcast.trans (by omega)
  have hpow :=
    powTable_meets (P := program) (p := 50) (d := d + 1) (μ := μ) (dst := bankPowers) (L := 2 * N + 1) (b := 2) rfl hw
      hpowerSpace hpowBound
  apply Meets.of_body main
  unfold body args time
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    first
    | refine _root_.Light.Ends.callToThen (hpow _ (by omega)) ?_ ?_ ?_ ?_
    | refine _root_.Light.Ends.callToThen hpow ?_ ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, LightWeightedWantedRows.args,
            LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args, LightWeightedWantedQuery.args,
            LightWeightedNearPair.args, powTableTime]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [LightWeightedWantedRows.args, LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args,
              LightWeightedWantedQuery.args, LightWeightedNearPair.args, powTableTime] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 => omega
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, LightWeightedWantedRows.args,
            LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args, LightWeightedWantedQuery.args,
            LightWeightedNearPair.args, powTableTime] <;> omega)
    on_goal -1 =>
      (rintro powerResult μp ⟨hpowSeg, hpowOutside⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
  have hpowerPrefix : Kept μ μp keyBase := by
    intro x hx
    exact hpowOutside x (Or.inl (by omega))
  have hcodesP : ∀ j < f.nb, μp (f.bank + j) = (address (E.word j) : ℤ) :=
    by
    intro j hj
    rw [hpowerPrefix _ (by omega)]
    exact hcodes j hj
  have hsourceFp : ∀ k < groups, ∀ j < f.nb, μp (fsource + k * f.nb + j) = F k (E.word j) :=
    by
    intro k hk j hj
    have hm := Nat.mul_le_mul_right f.nb (show k + 1 ≤ groups by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    rw [hpowerPrefix _ (by omega)]
    exact hsourceF k hk j hj
  have hsourceGp : ∀ k < groups, ∀ j < f.nb, μp (gsource + k * f.nb + j) = G k (E.word j) :=
    by
    intro k hk j hj
    have hm := Nat.mul_le_mul_right f.nb (show k + 1 ≤ groups by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    rw [hpowerPrefix _ (by omega)]
    exact hsourceG k hk j hj
  have hbank :=
    (LightWeightedGroupedBanks.meets (d := d + 1) E F G μp hw ha hfs hgs hmeta hpows hfg hgh hbankSpace hword hNword
          hgroupsWord hcodesP hsourceFp hsourceGp (powers_of_segment hpowSeg) hsorted hF hG hforwardWord hproductWord
          hinverseWord hL hn (by omega)).append
      tail
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    first
    | refine _root_.Light.Ends.callToThen (hbank _ (by omega)) ?_ ?_ ?_ ?_
    | refine _root_.Light.Ends.callToThen hbank ?_ ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, LightWeightedWantedRows.args,
            LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args, LightWeightedWantedQuery.args,
            LightWeightedNearPair.args, LightWeightedGroupedBanks.time, powTableTime]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [LightWeightedWantedRows.args, LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args,
              LightWeightedWantedQuery.args, LightWeightedNearPair.args, LightWeightedGroupedBanks.time,
              powTableTime] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 => omega
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, LightWeightedWantedRows.args,
            LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args, LightWeightedWantedQuery.args,
            LightWeightedNearPair.args, LightWeightedGroupedBanks.time, powTableTime] <;> omega)
    on_goal -1 =>
      (rintro bankResult ν ⟨hFst, hGst, hHst, hkeep, hpowers'⟩;
        try with_unfolding_none refine _root_.Light.Ends.skip ?_)
  have hprefix : Kept μ ν keyBase := by
    intro x hx
    exact (hkeep x (Or.inl hx) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).trans (hpowerPrefix x hx)
  have hcodes' : ∀ j < f.nb, ν (f.bank + j) = (address (E.word j) : ℤ) :=
    by
    intro j hj
    rw [hprefix _ (by omega)]
    exact hcodes j hj
  have hsnapshot :
    ∀ j < count,
      Snapshot lim out (hbase + group j * ((N + 1) * f.nb)) caps
        (sourceConfig f fbase ((N + 1) * f.nb) (N * f.nb) (group j))
        (sourceConfig g gbase ((N + 1) * f.nb) (N * f.nb) (group j)) ν (Q j) E (F (group j)) (G (group j)) :=
    by
    intro j hj
    apply (hplan j hj).snapshot hcodes'
    · exact LightWeightedWantedQuery.source_bank_read E (F (group j)) ν (hFst (group j) (hgroup j hj))
    · exact LightWeightedWantedQuery.source_bank_read E (G (group j)) ν (hGst (group j) (hgroup j hj))
    ·
      exact
        LightWeightedWantedQuery.assembled_inverse_bank E (F (group j)) (G (group j)) ν (hHst (group j) (hgroup j hj))
  have hrowsGroup : ∀ j < count, ν (records + 3 * j + 2) = (group j : ℤ) :=
    by
    intro j hj
    rw [hprefix _ (by omega)]
    exact hreadGroup j hj
  have hrowsQ : ∀ j < count, ν (records + 3 * j + 1) = (address (Q j) : ℤ) :=
    by
    intro j hj
    rw [hprefix _ (by omega)]
    exact hreadQ j hj
  have hrows :=
    LightWeightedWantedRows.meets (P := program) (pMain := 62) (pRow := 61) (pPrepare := 60) (d := d + 1) (bankValues :=
      hbase) rows row prepared library f g Qstar Q group F G E ν hw (by omega) hdst hspace (by omega) hfg hgh hHdst
      (by ring) rfl hrowsGroup hrowsQ hgroup hRank (by omega) hcountWord hstrideWord htailWord hsnapshot htime
      (by omega)
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    first
    | refine _root_.Light.Ends.callToThen (hrows _ (by omega)) ?_ ?_ ?_ ?_
    | refine _root_.Light.Ends.callToThen hrows ?_ ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, LightWeightedWantedRows.args,
            LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args, LightWeightedWantedQuery.args,
            LightWeightedNearPair.args, LightWeightedGroupedBanks.time, LightWeightedWantedRows.time, powTableTime]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [LightWeightedWantedRows.args, LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args,
              LightWeightedWantedQuery.args, LightWeightedNearPair.args, LightWeightedGroupedBanks.time,
              LightWeightedWantedRows.time, powTableTime] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 => omega
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, LightWeightedWantedRows.args,
            LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args, LightWeightedWantedQuery.args,
            LightWeightedNearPair.args, LightWeightedGroupedBanks.time, LightWeightedWantedRows.time, powTableTime] <;> omega)
    on_goal -1 => (rintro result ξ ⟨hrowsKeep, hout⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
  refine ⟨?_, hout⟩
  intro x hx
  exact (hrowsKeep x (by omega)).trans (hprefix x hx)
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedCountFrontend

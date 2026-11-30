-- Prove2me | solution 1 for ThreeSum.WeightedCountExecutionFactory.Ready.run
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T15:20:24.127412+00:00
-- url     : https://prove2.me/submissions/75fa6fed-cb51-4b6e-aef7-97f6a1379321

import Definitions.hex_5c.hex_03.Def_Submission_Weighted_SourceCountHost
import Definitions.hex_3b.hex_50.Def_Submission_ThreeSum_TernarySourceExecutionFactory
import Definitions.hex_af.hex_33.Def_Submission_Weighted_FrontendResources
import Definitions.hex_80.hex_c5.Def_Submission_Weighted_CountExecutionFactory
import Theorems.hex_83.hex_2c.Thm_Light_SolvesN_meets
import Theorems.hex_50.hex_fb.Thm_Light_Solves_meets
import Definitions.hex_a9.hex_f0.Def_WeightedCache3SUM_Alias_fe1d986d2522f297
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
import Definitions.hex_f4.hex_a7.Def_WeightedCache3SUM_Alias_9c326f345c0ba28d
import Definitions.hex_92.hex_3d.Def_WeightedCache3SUM_Alias_d7235e9f603abd3f
import Theorems.hex_73.hex_14.Thm_ThreeSum_LightCacheEnumeration_meets
import Definitions.hex_d9.hex_23.Def_WeightedCache3SUM_Alias_cd0e44d57dc54f82
import Theorems.hex_1e.hex_4d.Thm_ThreeSum_LightFiniteTable_meets
import Definitions.hex_70.hex_43.Def_WeightedCache3SUM_Alias_54cf43efc96d8adf
import Definitions.hex_cd.hex_d7.Def_WeightedCache3SUM_Alias_eb65baeba73fd57c
import Definitions.hex_36.hex_a6.Def_WeightedCache3SUM_Alias_3b3552e2795ab46d
import Definitions.hex_a4.hex_0e.Def_WeightedCache3SUM_Alias_3252ff1ef14149f2
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_e2.hex_26.Def_WeightedCache3SUM_Alias_d061ef657958844a
import Definitions.hex_b6.hex_b6.Def_WeightedCache3SUM_Alias_e1d95931a2ead3e4
import Theorems.hex_09.hex_58.Thm_ThreeSum_LightModuloCounts_Procs_meets
import Definitions.hex_a2.hex_95.Def_WeightedCache3SUM_Alias_03cdb09d18890d4e
import Definitions.hex_0e.hex_d6.Def_WeightedCache3SUM_Alias_aeb4de5e6b301b55
import Definitions.hex_62.hex_49.Def_WeightedCache3SUM_Alias_375bd97fc128be02
import Definitions.hex_db.hex_4d.Def_WeightedCache3SUM_Alias_9a4576158068ee52
import Definitions.hex_5a.hex_92.Def_WeightedCache3SUM_Alias_4b4040d8de1fb856
import Definitions.hex_f1.hex_66.Def_WeightedCache3SUM_Alias_32e47c9a32bb047b
import Theorems.hex_0f.hex_33.Thm_ThreeSum_LightReportingAffine_meets
import Definitions.hex_3f.hex_7e.Def_WeightedCache3SUM_Alias_9b3006da0fcbdf4e
import Theorems.hex_8f.hex_c2.Thm_ThreeSum_LightScaleArray_meets
import Theorems.hex_0a.hex_05.Thm_ThreeSum_LightSignedFiniteTable_meets
import Definitions.hex_43.hex_31.Def_WeightedCache3SUM_Alias_db7e3579c631dfa5
import Definitions.hex_c7.hex_4b.Def_WeightedCache3SUM_Alias_8c6e823b5fcef3e6
import Definitions.hex_14.hex_98.Def_WeightedCache3SUM_Alias_3b570d79c28763f9
import Definitions.hex_de.hex_a3.Def_WeightedCache3SUM_Alias_075817043fa4e845
import Definitions.hex_34.hex_65.Def_WeightedCache3SUM_Alias_724c353a3aa82655
import Theorems.hex_04.hex_5c.Thm_ThreeSum_LightSourceResidues_meets
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Theorems.hex_86.hex_bf.Thm_ThreeSum_LightTernaryBankAssembly_meets
import Theorems.hex_9a.hex_c2.Thm_ThreeSum_LightTernaryCountFrontend_meets
import Theorems.hex_00.hex_2d.Thm_ThreeSum_LightTernaryDivide_meets
import Theorems.hex_46.hex_ea.Thm_ThreeSum_LightTernaryEnumeration_meets
import Theorems.hex_ac.hex_2a.Thm_ThreeSum_LightTernaryEulerMemo_meets
import Theorems.hex_83.hex_b2.Thm_ThreeSum_LightTernaryEulerMetadata_meets
import Theorems.hex_87.hex_cd.Thm_ThreeSum_LightTernaryEulerRow_meets
import Theorems.hex_09.hex_6f.Thm_ThreeSum_LightTernaryEulerScan_meets
import Theorems.hex_a0.hex_a0.Thm_ThreeSum_LightTernaryGroupBankStep_meets
import Theorems.hex_46.hex_56.Thm_ThreeSum_LightTernaryGroupedBanks_meets
import Theorems.hex_ce.hex_a4.Thm_ThreeSum_LightTernaryGroupedSourceKeys_meets
import Theorems.hex_f4.hex_16.Thm_ThreeSum_LightTernaryGroupedSources_meets
import Theorems.hex_71.hex_a4.Thm_ThreeSum_LightTernaryInversePass_meets
import Theorems.hex_44.hex_d4.Thm_ThreeSum_LightTernaryMetadata_meets
import Theorems.hex_1e.hex_34.Thm_ThreeSum_LightTernaryNearDigits_meets
import Theorems.hex_93.hex_24.Thm_ThreeSum_LightTernaryNearEnumerationMain_meets
import Theorems.hex_2e.hex_b1.Thm_ThreeSum_LightTernaryNearSourceWords_meets
import Theorems.hex_13.hex_b5.Thm_ThreeSum_LightTernaryNearSource_meets
import Theorems.hex_42.hex_50.Thm_ThreeSum_LightTernaryPass_meets
import Theorems.hex_64.hex_97.Thm_ThreeSum_LightTernaryPredecessorTable_meets
import Theorems.hex_75.hex_1f.Thm_ThreeSum_LightTernaryPredecessor_meets
import Theorems.hex_20.hex_08.Thm_ThreeSum_LightTernaryPreparedState_Snapshot_meets
import Theorems.hex_5a.hex_25.Thm_ThreeSum_LightTernaryProduct_meets
import Theorems.hex_ad.hex_e8.Thm_ThreeSum_LightTernaryQueryLookup_meets
import Theorems.hex_4d.hex_ff.Thm_ThreeSum_LightTernaryRankTable_meets
import Theorems.hex_bb.hex_4c.Thm_ThreeSum_LightTernaryRank_meets
import Theorems.hex_56.hex_4b.Thm_ThreeSum_LightTernarySourceHistogram_meets
import Theorems.hex_da.hex_09.Thm_ThreeSum_LightTernarySourceKeys_meets
import Theorems.hex_85.hex_35.Thm_ThreeSum_LightTernaryWantedRowDispatch_meets
import Theorems.hex_77.hex_6b.Thm_ThreeSum_LightTernaryWeightedHistogram_meets
import Definitions.hex_55.hex_b3.Def_WeightedCache3SUM_Alias_7018b9952430b957
import Definitions.hex_55.hex_91.Def_WeightedCache3SUM_Alias_5471e369d555e9e5
import Theorems.hex_87.hex_36.Thm_ThreeSum_LightWeightedBankAssembly_meets
import Theorems.hex_21.hex_4f.Thm_ThreeSum_LightWeightedCost_meets
import Theorems.hex_0c.hex_b9.Thm_ThreeSum_LightWeightedCountFrontend_meets
import Theorems.hex_cc.hex_b2.Thm_ThreeSum_LightWeightedEulerMetadata_meets
import Theorems.hex_79.hex_2b.Thm_ThreeSum_LightWeightedGroupBankStep_meets
import Theorems.hex_91.hex_b1.Thm_ThreeSum_LightWeightedGroupedBanks_meets
import Theorems.hex_2e.hex_0c.Thm_ThreeSum_LightWeightedNearDigits_meets
import Theorems.hex_66.hex_2d.Thm_ThreeSum_LightWeightedNearEnumerationMain_meets
import Theorems.hex_db.hex_34.Thm_ThreeSum_LightWeightedNearSourceWords_meets
import Theorems.hex_78.hex_bd.Thm_ThreeSum_LightWeightedNearSource_meets
import Theorems.hex_e2.hex_bf.Thm_ThreeSum_LightWeightedPredecessorTable_meets
import Theorems.hex_17.hex_be.Thm_ThreeSum_LightWeightedPredecessor_meets
import Theorems.hex_ee.hex_a0.Thm_ThreeSum_LightWeightedPreparedState_Snapshot_meets
import Theorems.hex_79.hex_1e.Thm_ThreeSum_LightWeightedWantedRowDispatch_meets
import Theorems.hex_64.hex_79.Thm_ThreeSum_ReportingHostRelocation_meets


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedCountExecutionFactory
open Light TernaryJointType TernaryBank TernaryCodeSemantics
open WeightedBankStageModel
open WeightedBankEnumeration (cacheCost)
open LightWeightedNearPair LightWeightedWantedRowDispatch LightWeightedPreparedState
open LightSubsetAddress
namespace ThreeSum.WeightedCountExecutionFactory
namespace Ready
theorem _root_.solution {N : ℕ} {S : Setup N} {lim : Limits} {d : ℕ} {μ : ℕ→ℤ}
    {F G : ℕ→TritWord N→ℤ} (H : Ready S lim d μ F G)
    (hsourceF : LightWeightedSourceCountHost.BankReads μ S.fsource S.groups S.f.nb
      (fun g r => F g (S.E.word r)))
    (hsourceG : LightWeightedSourceCountHost.BankReads μ S.gsource S.groups S.f.nb
      (fun g r => G g (S.E.word r))) :
    Meets lim LightWeightedCountFrontend.program 63 d S.argv μ S.runtime
      (fun _ ν => Kept μ ν S.keyBase ∧ ∀ j<S.count,
        ν (S.dst+j)=LightWeightedWantedRows.score F G S.group S.Q j) := by
  exact LightWeightedCountFrontend.meets S.f S.g S.Qstar S.Q S.group F G S.E μ
    H.hw H.ha H.hfs H.hgs H.hmeta H.hpows H.hfg H.hgh H.hHdst H.hword H.hNword H.hgroupsWord H.hcodes hsourceF hsourceG H.hsorted H.hF H.hG H.hforwardWord H.hproductWord H.hinverseWord H.hL H.hn H.hrecords H.hdst H.hspace H.hreadGroup H.hreadQ H.hgroup H.hRank H.hcountWord H.hstrideWord H.htailWord H.hplan H.htime H.hd
end Ready
end ThreeSum.WeightedCountExecutionFactory

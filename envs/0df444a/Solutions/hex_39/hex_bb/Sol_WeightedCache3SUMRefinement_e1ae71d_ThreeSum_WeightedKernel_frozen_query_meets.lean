-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedKernel.frozen_query_meets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T10:38:58.756196+00:00
-- url     : https://prove2.me/submissions/47625a69-f72a-426d-82d0-5fc31eeb3566

import Definitions.hex_b8.hex_2b.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_NearSourceWords
import Definitions.hex_27.hex_c3.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_BankStages
import Definitions.hex_a7.hex_ad.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_BankCanonical
import Definitions.hex_26.hex_41.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_LightEnumeration
import Definitions.hex_5f.hex_d9.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_LightNearEnumerationMain
import Definitions.hex_da.hex_a7.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_FrozenPhysical
import Definitions.hex_3c.hex_11.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_NearSetup
import Definitions.hex_b6.hex_e7.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_KernelProgram
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
import Definitions.hex_a4.hex_0e.Def_WeightedCache3SUM_Alias_3252ff1ef14149f2
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_db.hex_4d.Def_WeightedCache3SUM_Alias_9a4576158068ee52
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Theorems.hex_00.hex_2d.Thm_ThreeSum_LightTernaryDivide_meets
import Theorems.hex_46.hex_ea.Thm_ThreeSum_LightTernaryEnumeration_meets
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
import Theorems.hex_cf.hex_40.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightCacheEnumeration_meets
import Theorems.hex_00.hex_fd.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedCost_meets
import Theorems.hex_dd.hex_f3.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedEulerMetadata_meets
import Theorems.hex_1b.hex_c2.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearDigits_meets
import Theorems.hex_bc.hex_b8.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearEnumerationMain_meets
import Theorems.hex_7a.hex_58.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearSourceWords_meets
import Theorems.hex_cf.hex_61.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearSource_meets
import Theorems.hex_36.hex_6f.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedPredecessorTable_meets
import Theorems.hex_0e.hex_5a.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedPredecessor_meets


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedKernel
open Light ThreeSum.LightSubsetAddress
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryEuler
open ThreeSum.WeightedBankEnumeration (cacheCost)
open ThreeSum.TernaryCodeSemantics ThreeSum.WeightedPhysicalEuler
open ThreeSum.WeightedBankStageModel ThreeSum.TernaryFrozenQueryStages
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
variable {lim : Limits}
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedKernel
theorem _root_.solution {N : ℕ}
    (T bankCodes bankCount bankValues nearCodes nearCount nearValues powers L U : ℕ)
    (bankWords nearWords : ℕ→TritWord N) (H : TritWord N→ℤ) (Q : TritWord N) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word)
    (hbankCodesSpace : bankCodes+bankCount≤lim.space)
    (hbankValuesSpace : bankValues+(N+1)*bankCount≤lim.space)
    (hnearCodesSpace : nearCodes+nearCount≤lim.space)
    (hnearValuesSpace : nearValues+nearCount≤lim.space)
    (hspace : powers+(2*N+1)≤lim.space)
    (hword : ((bankCount+nearCount+2^(2*N+1)+16 : ℕ) : ℤ)≤lim.word)
    (hNword : 2*(N : ℤ)+3≤lim.word)
    (hcutWord : (T : ℤ)+1≤lim.word)
    (hcostWord : ((2740*N+3000 : ℕ) : ℤ)≤lim.word)
    (hvalueWord : 4*((4^N : ℕ) : ℤ)*(U : ℤ)+3≤lim.word)
    (hpowers : Powers μ powers (2*N)) (hL : L≤2*N)
    (hbankSmall : bankCount<2^L) (hnearSmall : nearCount<2^L)
    (hH : ∀ R, |H R|≤(U : ℤ))
    (hbankRead : ∀ j<bankCount, μ (bankCodes+j)=(address (bankWords j) : ℤ))
    (hbankSorted : ∀ i j, i<j → j<bankCount → address (bankWords i)<address (bankWords j))
    (hbankPresent : ∀ R : TritWord N, WeightedFrozenQueryCost.cacheCost R≤T → ∃ j<bankCount, bankWords j=R)
    (hbankValues : ∀ K≤N, ∀ j<bankCount, μ (bankValues+K*bankCount+j)=stageValue K H (bankWords j))
    (hnearRead : ∀ j<nearCount, μ (nearCodes+j)=(address (nearWords j) : ℤ))
    (hnearSorted : ∀ i j, i<j → j<nearCount → address (nearWords i)<address (nearWords j))
    (hnearPresent : ∀ R : TritWord N, Below R Q → T<WeightedFrozenQueryCost.cacheCost R → ∃ j<nearCount, nearWords j=R)
    (hnearValues : ∀ j<nearCount, μ (nearValues+j)=H (nearWords j)) :
    ∀ K≤N, ∀ R : TritWord N, Below R Q → ∀ d, d+K+2*N+L+3≤lim.depth →
      Meets lim program 33 d
        (LightWeightedFrozenQuery.inputs N K (WeightedFrozenQueryCost.cacheCost R) T (address R) bankCodes bankCount bankValues
          nearCodes nearCount nearValues powers L) μ (LightWeightedFrozenQuery.queryTime L T K R)
        (fun v μ' => v=stageValue K H R ∧ μ'=μ) := by
  exact LightWeightedFrozenQuery.meets (P := program)
    (pMain := 33) (pLookup := 34) (pSearch := 13) (pDigit := 7) (pZero := 11) (pErase := 10)
    rfl rfl rfl rfl rfl rfl
    T bankCodes bankCount bankValues nearCodes nearCount nearValues powers L U
    bankWords nearWords H Q μ hw hbankCodesSpace hbankValuesSpace hnearCodesSpace hnearValuesSpace
    hspace hword hNword hcutWord hcostWord hvalueWord hpowers hL hbankSmall hnearSmall hH
    hbankRead hbankSorted hbankPresent hbankValues hnearRead hnearSorted hnearPresent hnearValues
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedKernel

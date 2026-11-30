-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalOversizeRates.goodBlock_eventually
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T11:39:57.295318+00:00
-- url     : https://prove2.me/submissions/3ee23d53-89a6-4e4f-b457-a0558821ed2f

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_3f.hex_15.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryOversizePrime
import Definitions.hex_8b.hex_65.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryFiniteLedger
import Definitions.hex_81.hex_11.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryOversizeRates
import Theorems.hex_31.hex_a2.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalOversizeRates_bank_charge_tendsto
import Theorems.hex_73.hex_0d.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalOversizeRates_endpoint_charge_tendsto
import Theorems.hex_fb.hex_5c.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalOversizeRates_query_charge_tendsto
import Theorems.hex_81.hex_bc.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalOversizeRates_histogram_charge_tendsto
import Theorems.hex_d9.hex_d7.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalOversizeRates_incidence_charge_tendsto
import Theorems.hex_72.hex_ac.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalFiniteLedger_bank_charge_tendsto
import Theorems.hex_99.hex_af.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalFiniteLedger_endpoint_charge_tendsto
import Theorems.hex_8f.hex_18.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalFiniteLedger_histogram_charge_tendsto
import Theorems.hex_41.hex_77.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalFiniteLedger_incidence_charge_tendsto
import Theorems.hex_10.hex_98.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalFiniteLedger_query_charge_tendsto
import Theorems.hex_85.hex_72.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalParameters_ledger_individual_bounds


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalOversizeRates
open Filter Real WeightedGlobalParameters WeightedGlobalEntropyRates WeightedGlobalCoverScale
open WeightedGlobalLocalParameters WeightedGlobalOversizePrime
open scoped Topology
set_option maxHeartbeats 1000000
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalOversizeRates
theorem _root_.solution {K : ℕ} (hK : 100000000000000000000 ≤ K) :
    ∀ᶠ m : ℕ in atTop, GoodBlock K m := by
  have hk : 0 < K := by omega
  have hkR : (0 : ℝ) < K := by exact_mod_cast hk
  have hkR' : (100000000000000000000 : ℝ) ≤ K := by exact_mod_cast hK
  have h8 : 8/(K : ℝ) < (1/25000000000000 : ℝ) := (div_lt_iff₀ hkR).mpr (by linarith)
  have h10 : 10/(K : ℝ) < (1/25000000000000 : ℝ) := (div_lt_iff₀ hkR).mpr (by linarith)
  obtain ⟨hB,hQ,hA,hP,hI⟩ := ledger_individual_bounds
  have he : certificateExponent+(1/25000000000000 : ℝ)=softCertificate := by norm_num [certificateExponent,softCertificate]
  have hb : 2*bankEntropy/Hpi+8/K<softCertificate := by linarith
  have hq : 2-partitionEntropy/Hpi+2*queryEntropy/Hpi+10/K<softCertificate := by linarith
  have ha : 2*Halpha/Hpi+8/K<softCertificate := by linarith
  have hp : 1+partitionEntropy/Hpi+10/K<softCertificate := by linarith
  have hi : 2-partitionEntropy/Hpi+10/K<softCertificate := by linarith
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (bank_charge_tendsto hk).eventually (gt_mem_nhds hb),
    (query_charge_tendsto hk).eventually (gt_mem_nhds hq),
    (endpoint_charge_tendsto hk).eventually (gt_mem_nhds ha),
    (histogram_charge_tendsto hk).eventually (gt_mem_nhds hp),
    (incidence_charge_tendsto hk).eventually (gt_mem_nhds hi)] with m hm hB hQ hA hP hI
  exact ⟨hm,hB,hQ,hA,hP,hI⟩
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalOversizeRates

-- Prove2me | solution 1 for ThreeSum.WeightedGlobalSignedParameters.simultaneous_parameters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:58:09.352132+00:00
-- url     : https://prove2.me/submissions/58bc0776-51c8-41d6-a7a2-cae26e61a495

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_d5.hex_a5.Def_Submission_Weighted_Global_TernarySignedPadding
import Definitions.hex_f2.hex_2f.Def_Submission_Weighted_Global_TernarySignedParameters
import Theorems.hex_2b.hex_30.Thm_ThreeSum_WeightedGlobalSignedParameters_native_large_eventually
import Theorems.hex_4e.hex_79.Thm_ThreeSum_WeightedGlobalSignedParameters_padding_slope_tendsto_zero
import Theorems.hex_83.hex_40.Thm_ThreeSum_WeightedGlobalSignedParameters_power_two_base
import Theorems.hex_3f.hex_bc.Thm_ThreeSum_WeightedGlobalFiniteLedger_goodBlock_eventually
import Theorems.hex_61.hex_09.Thm_ThreeSum_WeightedGlobalOversizeOverhead_small_overhead_eventually
import Theorems.hex_c5.hex_11.Thm_ThreeSum_WeightedGlobalOversizeRates_goodBlock_eventually


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalSignedParameters
open Filter Real WeightedGlobalSignedPadding WeightedGlobalCoverScale WeightedGlobalOversizeOverhead
open WeightedGlobalOversizePrime WeightedGlobalEntropyRates WeightedGlobalLocalParameters
open WeightedGlobalOversizeRates WeightedGlobalParameters
open scoped Topology
namespace ThreeSum.WeightedGlobalSignedParameters
theorem _root_.solution {K : ℕ} (hK : 100000000000000000000≤K)
    {κ : ℝ} (hκ : 0≤κ) (c d N : ℕ) :
    ∃ t m : ℕ, 0<t ∧ N≤m ∧ GoodBlock K m ∧
      overheadCharge (selectedMoment K) c d m<microAllowance K ∧
      carryExponent m (2^t) κ<microAllowance K ∧
      (2*K).factorial*(2^t)^(2*K)<nativePrime K m ∧
      2*(2^t)<nativePrime K m := by
  have hk : 0<K := by omega
  have hδ : 0<microAllowance K := by unfold microAllowance; positivity
  obtain ⟨t,ht,hbase,hslope⟩ := power_two_base hκ hδ
  have hpadd := padding_slope_tendsto_zero.eventually
    (gt_mem_nhds (half_pos hδ))
  have h : ∀ᶠ m : ℕ in atTop, N≤m ∧ GoodBlock K m ∧
      overheadCharge (selectedMoment K) c d m<microAllowance K ∧
      carryExponent m (2^t) κ<microAllowance K ∧
      (2*K).factorial*(2^t)^(2*K)<nativePrime K m ∧ 2*(2^t)<nativePrime K m := by
    filter_upwards [eventually_ge_atTop N,goodBlock_eventually hK,
      small_overhead_eventually hk c d,hpadd,
      native_large_eventually hk ((2*K).factorial*(2^t)^(2*K)),
      native_large_eventually hk (2*(2^t))] with m hN hg ho hpad hminor hp
    refine ⟨hN,hg,ho,?_,hminor,hp⟩
    unfold carryExponent
    linarith only [hslope,hpad]
  obtain ⟨m,hm⟩ := h.exists
  exact ⟨t,m,ht,hm⟩
end ThreeSum.WeightedGlobalSignedParameters

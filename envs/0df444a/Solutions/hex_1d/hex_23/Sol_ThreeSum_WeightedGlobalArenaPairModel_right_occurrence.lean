-- Prove2me | solution 1 for ThreeSum.WeightedGlobalArenaPairModel.right_occurrence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T17:27:57.673194+00:00
-- url     : https://prove2.me/submissions/01c4ee62-79ed-4ff8-8aa3-7acc745ada3d

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_49.hex_cb.Def_Submission_Weighted_Global_TernaryArenaSourceModel
import Definitions.hex_1d.hex_8b.Def_Submission_Weighted_Global_TernaryArenaQueryNative
import Definitions.hex_fc.hex_b9.Def_Submission_Weighted_Global_TernaryNativePairMoments
import Definitions.hex_19.hex_8a.Def_Submission_Weighted_Global_TernaryArenaPairModel
import Theorems.hex_a0.hex_07.Thm_Light_Ends_block
import Theorems.hex_64.hex_c7.Thm_Light_Seg_get
import Theorems.hex_1b.hex_25.Thm_ThreeSum_WeightedGlobalArenaQueryModel_group_code
import Theorems.hex_82.hex_cc.Thm_ThreeSum_WeightedGlobalArenaSourceModel_group_spec
import Theorems.hex_94.hex_a1.Thm_ThreeSum_WeightedGlobalNativeBlockPairs_occurrenceCode_injective


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaPairModel
open Finset TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps WeightedGlobalArenaSourceSetup
open WeightedGlobalNativePairMoments WeightedGlobalArenaSourceModel TernaryCoverLocal
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
variable {p m F r : ℕ} [Fact p.Prime]
variable (maps : Fin F→Weight m p) (τ cap : ℕ) (localQ : WeightedGlobalGoodOutputCatalog.Output m) (I : Input)
variable {maps τ cap localQ I}
namespace ThreeSum.WeightedGlobalArenaPairModel
theorem _root_.solution {i : ℕ} (hi : i<(Host (r := r) maps τ cap localQ I).front.count)
    (x : Pair (Host (r := r) maps τ cap localQ I) i) :
    (fun t => (WeightedGlobalCanonicalSourceBank.block true maps cap (rightIndex x) t).1)=
      (fun t => (outputBlock (maps := maps) (τ := τ) (cap := cap) (localQ := localQ) (I := I) hi t).1) := by
  apply WeightedGlobalNativeBlockPairs.occurrenceCode_injective
  have hg := (mem_filter.mp (mem_product.mp (mem_filter.mp x.property).1).2).2
  rw [←group_spec maps cap I true (rightIndex x)]
  change (source (r := r) maps cap I true).group x.val.2.2=_
  change (source (r := r) maps cap I true).group x.val.2.2=
    (TernaryWantedBatchIndex.get (entries (r := r) maps τ I) i).2.2 at hg
  rw [hg]
  exact WeightedGlobalArenaQueryModel.group_code maps τ I.targets I.positions I.requesterCount ⟨i,hi⟩
end ThreeSum.WeightedGlobalArenaPairModel

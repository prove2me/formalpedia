-- Prove2me | solution 1 for ThreeSum.MaskDifference.subsetMask_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:03:31.163433+00:00
-- url     : https://prove2.me/submissions/68031337-bb4a-4bce-8634-f1d285aa12db

import Definitions.hex_1c.hex_e0.Def_Submission_ThreeSum_SubsetAddress
import Definitions.hex_78.hex_c5.Def_Submission_ThreeSum_MaskDifference
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero



set_option autoImplicit false
open ThreeSum ThreeSum.MaskDifference
open Finset ThreeSum.SubsetAddress
namespace ThreeSum.MaskDifference
theorem _root_.solution {L : ℕ} (S : Finset (Fin L)) :
    subsetMask S = ∑ i ∈ S, 2^i.val := by
  simp [subsetMask,maskOf,natPositions]
end ThreeSum.MaskDifference

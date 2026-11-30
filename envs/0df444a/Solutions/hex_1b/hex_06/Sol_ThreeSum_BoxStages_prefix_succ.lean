-- Prove2me | solution 1 for ThreeSum.BoxStages.prefix_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:16:19.031943+00:00
-- url     : https://prove2.me/submissions/854b521c-cedb-47b0-834b-6136c4443121

import Definitions.hex_5f.hex_c1.Def_Submission_ThreeSum_SubsetStages
import Definitions.hex_21.hex_29.Def_Submission_ThreeSum_SparseBoxes
import Definitions.hex_af.hex_35.Def_Submission_ThreeSum_BoxStages
import Theorems.hex_ad.hex_80.Thm_ThreeSum_BoxStages_mem_prefix
import Theorems.hex_a1.hex_05.Thm_ThreeSum_BoxStages_prefix_zero
import Theorems.hex_b8.hex_6f.Thm_ThreeSum_BoxStages_prefix_all
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_b1.hex_fb.Thm_ThreeSum_SubsetStages_mem_suffix
import Theorems.hex_48.hex_d0.Thm_ThreeSum_SubsetStages_stageValue_all
import Theorems.hex_a5.hex_f5.Thm_ThreeSum_SubsetStages_stageValue_zero
import Theorems.hex_39.hex_0d.Thm_ThreeSum_SubsetStages_suffix_all
import Theorems.hex_2d.hex_8d.Thm_ThreeSum_SubsetStages_suffix_zero
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.SubsetStages.mem_suffix
attribute [local simp] ThreeSum.SubsetStages.stageValue_all
attribute [local simp] ThreeSum.SubsetStages.stageValue_zero
attribute [local simp] ThreeSum.SubsetStages.suffix_all
attribute [local simp] ThreeSum.SubsetStages.suffix_zero


attribute [local simp] ThreeSum.BoxStages.mem_prefix
attribute [local simp] ThreeSum.BoxStages.prefix_zero
attribute [local simp] ThreeSum.BoxStages.prefix_all

set_option autoImplicit false
open ThreeSum ThreeSum.BoxStages
open Finset
namespace ThreeSum.BoxStages
theorem _root_.solution {L j : ℕ} (hj : j < L) :
    initialCoords L (j+1) = insert (nextCoord j hj) (initialCoords L j) := by
  ext a
  simp only [mem_prefix,Finset.mem_insert,Fin.ext_iff,nextCoord]
  omega
end ThreeSum.BoxStages

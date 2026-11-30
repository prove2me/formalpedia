-- Prove2me | solution 1 for ThreeSum.SourceBandPairSlices.left_end
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:11:35.252383+00:00
-- url     : https://prove2.me/submissions/ca83e553-e650-4b4d-9c87-04e2fabe9c5d

import Definitions.hex_de.hex_d7.Def_Submission_ThreeSum_SourceBandPairData
import Definitions.hex_5b.hex_47.Def_Submission_ThreeSum_SourceBandPartition
import Definitions.hex_6a.hex_e1.Def_Submission_ThreeSum_SourceBandPairSlices
import Theorems.hex_69.hex_f7.Thm_ThreeSum_SourceBandPairSlices_histogram_end
import Theorems.hex_49.hex_5f.Thm_Light_Ends_next
import Theorems.hex_33.hex_c2.Thm_ThreeSum_SourceBandPairData_ordered


set_option autoImplicit false
open ThreeSum ThreeSum.SourceBandPairSlices
open Light BandPartition SourceBandLayout SourceBandPairData
namespace ThreeSum.SourceBandPairSlices
theorem _root_.solution (base NL NR g m i : ℕ) :
    histLeft base NL NR g m i+m ≤ next base NL NR g m := by
  have ho := ordered base NL NR g m
  exact histogram_end (by change rightBase base NL g m ≤ next base NL NR g m; omega)
    (by unfold next; omega)
end ThreeSum.SourceBandPairSlices

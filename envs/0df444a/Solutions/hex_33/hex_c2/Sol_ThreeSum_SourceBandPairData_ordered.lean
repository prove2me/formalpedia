-- Prove2me | solution 1 for ThreeSum.SourceBandPairData.ordered
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:05:43.388026+00:00
-- url     : https://prove2.me/submissions/7f8490b0-3dbc-499b-aa06-41d232a21684

import Definitions.hex_86.hex_7f.Def_Submission_ThreeSum_SourceBandData
import Definitions.hex_de.hex_d7.Def_Submission_ThreeSum_SourceBandPairData
import Theorems.hex_8e.hex_c9.Thm_ThreeSum_SourceBandPairData_work_ge
import Theorems.hex_49.hex_5f.Thm_Light_Ends_next


set_option autoImplicit false
open ThreeSum ThreeSum.SourceBandPairData
open Light BandPartition
namespace ThreeSum.SourceBandPairData
theorem _root_.solution (base NL NR g m : ℕ) :
    leftBase base ≤ rightBase base NL g m ∧
    rightBase base NL g m ≤ zeroBase base NL NR g m ∧
    zeroBase base NL NR g m < next base NL NR g m := by
  exact ⟨work_ge _ _ _ _,work_ge _ _ _ _,by unfold next; omega⟩
end ThreeSum.SourceBandPairData

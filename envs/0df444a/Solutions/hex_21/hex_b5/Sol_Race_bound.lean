-- Prove2me | solution 1 for Race.bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T05:36:04.641422+00:00
-- url     : https://prove2.me/submissions/2ae83495-ccd1-42e2-9123-3d9fc532bf4c

import Definitions.hex_df.hex_b3.Def_Submission_EndStatement
import Definitions.hex_a0.hex_08.Def_Submission_Weighted
import Definitions.hex_5d.hex_35.Def_Submission
import Theorems.hex_f4.hex_41.Thm_ThreeSum_LightKaratsuba_ProductAt_bound
import Theorems.hex_38.hex_fa.Thm_ThreeSum_WeightedGlobalArenaQueryTime_bound
import Theorems.hex_df.hex_1e.Thm_ThreeSum_WeightedGlobalArenaSourceValues_bound
import Theorems.hex_37.hex_44.Thm_WeightedRace_bound


set_option autoImplicit false

namespace Race
theorem _root_.solution :
    EndStatement.ThreeSum.SolvedInTime ((96013971 : Rat) / 50000000) :=
  WeightedRace.bound
end Race

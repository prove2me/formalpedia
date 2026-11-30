-- Prove2me | solution 1 for ThreeSum.LightWeightedGlobalSeedScore.wanted_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T14:23:54.978544+00:00
-- url     : https://prove2.me/submissions/12792d23-19c8-4181-8c34-d104f4563d81

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_37.hex_d0.Def_Submission_ThreeSum_LightStoredSpan
import Definitions.hex_32.hex_d4.Def_Submission_ThreeSum_LightTernaryAppendKeys
import Definitions.hex_b5.hex_59.Def_Submission_ThreeSum_LightTernaryWantedBatch
import Definitions.hex_e7.hex_d6.Def_Submission_ThreeSum_LightOriginalCollisionScore
import Definitions.hex_12.hex_08.Def_Submission_Weighted_Global_LightTernaryTensorDriver
import Definitions.hex_8a.hex_48.Def_Submission_Weighted_Global_LightTernarySeedScore

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightWeightedGlobalSeedScore
open Light
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
namespace ThreeSum.LightWeightedGlobalSeedScore
theorem _root_.solution (p R S : ℕ) (raws : List ℤ) (words maps : List ℕ) :
    (LightTernaryWantedBatch.program p R S raws words maps).length=5 := rfl
end ThreeSum.LightWeightedGlobalSeedScore

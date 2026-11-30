-- Prove2me | solution 1 for ThreeSum.LightOriginalCollisionCleanup.program_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:43:58.533479+00:00
-- url     : https://prove2.me/submissions/da8dd443-35e4-432d-8343-9c2feab656eb

import Definitions.hex_c6.hex_0d.Def_Submission_ThreeSum_LightDeletedTwoSum
import Definitions.hex_cc.hex_53.Def_Submission_ThreeSum_TernaryOriginalCollisions
import Definitions.hex_a2.hex_ee.Def_Submission_ThreeSum_LightOriginalCollisionCleanup

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightOriginalCollisionCleanup
open Light ThreeSum.LightSubsetAddress
open ThreeSum.LightOriginalBucketFilter
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightOriginalCollisionCleanup
theorem _root_.solution : program.length=6 := rfl
end ThreeSum.LightOriginalCollisionCleanup

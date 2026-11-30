-- Prove2me | solution 1 for ThreeSum.LocalParameterBounds.pow_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:48:35.743578+00:00
-- url     : https://prove2.me/submissions/85e36ee0-f630-47ff-a359-baacc277f63f

import Definitions.hex_7c.hex_da.Def_Submission_ThreeSum_LightLocalParameters
import Definitions.hex_96.hex_36.Def_Submission_ThreeSum_Scales
import Definitions.hex_2c.hex_74.Def_Submission_ThreeSum_LocalParameterBounds

set_option autoImplicit false
open ThreeSum ThreeSum.LocalParameterBounds
open LocalCoverBounds
set_option maxHeartbeats 1000000
namespace ThreeSum.LocalParameterBounds
theorem _root_.solution (e : ℕ) : 1 ≤ (2 : ℕ)^e := Nat.pos_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
end ThreeSum.LocalParameterBounds

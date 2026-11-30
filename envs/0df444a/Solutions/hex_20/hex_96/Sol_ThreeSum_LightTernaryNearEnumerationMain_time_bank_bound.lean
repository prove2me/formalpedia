-- Prove2me | solution 1 for ThreeSum.LightTernaryNearEnumerationMain.time_bank_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:02:03.356661+00:00
-- url     : https://prove2.me/submissions/4215bc1b-8e65-444e-8fd0-00645c29748a

import Definitions.hex_1e.hex_2d.Def_Submission_ThreeSum_LightTernaryNearEnumeration
import Definitions.hex_c8.hex_c6.Def_Submission_ThreeSum_TernaryNearBankEnumeration
import Definitions.hex_13.hex_79.Def_Submission_ThreeSum_LightTernaryNearEnumerationMain
import Theorems.hex_1f.hex_f8.Thm_ThreeSum_TernaryNearBankEnumeration_visits_le_nearWords


set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryNearEnumerationMain
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryAddresses
open ThreeSum.TernaryNearEnumeration ThreeSum.LightTernaryNearEnumeration
set_option maxHeartbeats 3000000
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightTernaryNearEnumerationMain
theorem _root_.solution {N : ℕ} (Q : ThreeSum.TernaryJointType.TritWord N) (D : ℕ) :
    time (ThreeSum.TernaryBankEnumeration.wordList Q) D ≤
      900*((N+1)*(ThreeSum.TernaryBank.nearWords Q D).card) :=
  Nat.mul_le_mul_left 900 (ThreeSum.TernaryNearBankEnumeration.visits_le_nearWords Q D)
end ThreeSum.LightTernaryNearEnumerationMain

-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.repairMpd_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:02:08.738321+00:00
-- url     : https://prove2.me/submissions/e7225e12-76d6-438c-8eac-a8b5fff7d129

import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AGlobalC2
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ} (hp : 2 < p) (hd : 2 ≤ d) :
    0 < repairMpd p d := by
  unfold repairMpd
  split_ifs
  · positivity
  · have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast
      (lt_of_lt_of_le (by decide : 1 < 2) hd))
    positivity
end V7.Stage5AboveTwoLowerS5A2Envelope

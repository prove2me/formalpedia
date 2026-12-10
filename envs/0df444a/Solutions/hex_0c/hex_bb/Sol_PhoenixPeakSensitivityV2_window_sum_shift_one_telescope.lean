-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.window_sum_shift_one_telescope
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:45:08.774055+00:00
-- url     : https://prove2.me/submissions/7973baf9-ae2f-4c82-a416-4f8f38d4947a

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (t W : Nat) :
    windowSum p (t + 1) W - windowSum p t W = p (t + W) - p t := by
  induction W with
  | zero => simp [windowSum]
  | succ W ih =>
    simp only [windowSum]
    have hidx : t + 1 + W = t + (W + 1) := by omega
    rw [hidx]
    omega

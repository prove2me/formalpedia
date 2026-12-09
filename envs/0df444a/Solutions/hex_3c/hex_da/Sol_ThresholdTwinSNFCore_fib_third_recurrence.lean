-- Prove2me | solution 1 for ThresholdTwinSNFCore.fib_third_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:41:22.603533+00:00
-- url     : https://prove2.me/submissions/af27b143-28da-4563-b9a3-ad098585339f

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem solution (k : Nat) :
    fib (3 * (k + 2) + 2) = 4 * fib (3 * (k + 1) + 2) + fib (3 * k + 2) := by
  have h0 : 3 * (k + 2) + 2 = (3 * k + 6) + 2 := by omega
  have h1 : 3 * (k + 1) + 2 = (3 * k + 3) + 2 := by omega
  rw [h0, h1]
  simp only [fib]
  omega

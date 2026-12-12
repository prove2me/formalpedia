-- Prove2me | solution 1 for BealCycle17.wave12_6_8924_trillion_ledger
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:22:35.868868+00:00
-- url     : https://prove2.me/submissions/5146bf94-5838-4c96-9bcf-7897c960cf2d

import Definitions.hex_b9.hex_4e.Def_BealCycle17_9C492S

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle17

theorem solution :
    331049684444 + 133762271829 + 74815122619 + 340332256012 = 879959334904 ∧
    6012484134858 + 879959334904 = 6892443469762 ∧
    (3180 : Nat) ^ 11 < 2 ^ 128 ∧
    (180 : Nat) ^ 17 < 2 ^ 128 ∧
    (105 : Nat) ^ 19 < 2 ^ 128 ∧
    (10000000 : Nat) ^ 5 < 2 ^ 128 := by
  decide

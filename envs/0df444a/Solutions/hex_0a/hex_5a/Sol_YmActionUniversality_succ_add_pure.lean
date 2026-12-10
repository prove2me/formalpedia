-- Prove2me | solution 1 for YmActionUniversality.succ_add_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:46:26.674914+00:00
-- url     : https://prove2.me/submissions/5d68f014-b768-4f2a-b4a7-353cfba8d542

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality
theorem solution (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  omega

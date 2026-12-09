-- Prove2me | solution 1 for WindmillFriendsSNFCore.t11_hub_clique_deg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:41:47.210582+00:00
-- url     : https://prove2.me/submissions/a8f9b56c-358e-40e7-917b-4a36c1b5908f

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem solution (t m : Nat) :
    t * m + t * (m * m) = t * m * (1 + m) := by
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]

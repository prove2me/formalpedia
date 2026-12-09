-- Prove2me | solution 1 for SkewKasteleynCore.gauge_vertical_edge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:08:49.354009+00:00
-- url     : https://prove2.me/submissions/5c8b79dc-fe6e-4ad6-b878-a4228244bc62

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (r c : Nat) :
    (r * c + (r + 1) * c) % 2 = c % 2 := by
  have h : r * c + (r + 1) * c = 2 * (r * c) + c := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [h]
  omega

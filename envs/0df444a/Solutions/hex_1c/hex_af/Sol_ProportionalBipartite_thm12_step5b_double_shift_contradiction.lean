-- Prove2me | solution 1 for ProportionalBipartite.thm12_step5b_double_shift_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:47:17.744122+00:00
-- url     : https://prove2.me/submissions/c5ffa7ad-1fc9-42fe-9471-490ce0b8690d

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (k u_size a1 u1 u2 : Nat)
    (hk : 3 ≤ k)
    (ha1 : a1 ≤ 2)
    (hu1 : u1 + a1 ≤ k) (hu2 : u2 + 1 ≤ k)
    (hU : u1 + u2 ≤ u_size)
    (hB1 : u_size + 2 * (k - a1 - u1) ≤ 2 * k - 4)
    (hB2 : u_size + 2 * (k - 1 - u2) ≤ 2 * k - 4) : False := by omega

-- Prove2me | solution 2 for ProportionalBipartite.thm12_step5b_double_shift_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:48:34.177434+00:00
-- url     : https://prove2.me/submissions/c139c3e3-9500-46c1-b08a-f38d462f74f8

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (k u_size a1 u1 u2 : Nat)
    (hk : 3 ≤ k)
    (ha1 : a1 ≤ 2)
    (hu1 : u1 + a1 ≤ k) (hu2 : u2 + 1 ≤ k)
    (hU : u1 + u2 ≤ u_size)
    (hB1 : u_size + 2 * (k - a1 - u1) ≤ 2 * k - 4)
    (hB2 : u_size + 2 * (k - 1 - u2) ≤ 2 * k - 4) : False := by
  omega

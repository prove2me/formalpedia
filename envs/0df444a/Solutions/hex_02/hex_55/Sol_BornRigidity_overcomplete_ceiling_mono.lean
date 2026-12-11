-- Prove2me | solution 1 for BornRigidity.overcomplete_ceiling_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:35:03.946297+00:00
-- url     : https://prove2.me/submissions/09ce887f-2ebd-4935-834d-b03cd767acc7

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem solution (d N : Nat) (hN : N >= d + 2) :
    d * d * (d + 2) <= d * d * N :=
  Nat.mul_le_mul_left (d * d) hN

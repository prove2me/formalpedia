-- Prove2me | solution 1 for WoodallTropicalFarkas.uniform_in_dicut_base_polytope
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:49:17.3436+00:00
-- url     : https://prove2.me/submissions/86f7b4f3-299d-4ac1-b01d-f232195a3165

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (tau a b aS : Int)
    (hdicut : dicutSize tau a b aS >= tau) :
    tau * (1 - (a - b)) <= aS := by
  unfold dicutSize at hdicut
  have h1 : tau * (1 - (a - b)) = tau - tau * (a - b) := by
    rw [Int.mul_sub, Int.mul_one]
  omega

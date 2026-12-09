-- Prove2me | solution 1 for WoodallTropicalFarkas.tight_dicut_mod_tau
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:48:15.089774+00:00
-- url     : https://prove2.me/submissions/502d6e7b-f72f-4140-a57f-7e0b5e03cb87

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (tau a b aS : Int)
    (htight : dicutSize tau a b aS = tau) :
    aS = tau * (1 - (a - b)) := by
  unfold dicutSize at htight
  have h1 : tau * (1 - (a - b)) = tau - tau * (a - b) := by
    rw [Int.mul_sub, Int.mul_one]
  omega

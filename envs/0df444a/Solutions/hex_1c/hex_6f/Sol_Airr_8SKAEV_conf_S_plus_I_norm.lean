-- Prove2me | solution 1 for Airr_8SKAEV.conf_S_plus_I_norm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:48:57.455994+00:00
-- url     : https://prove2.me/submissions/9e4b0f3b-2e2c-4249-aebe-50510794a3eb

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (s q : Int) (hs : s * s = q) :
    (s + 1) * (-s + 1) = 1 - q := by
  rw [← hs, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  have hneg : s * (-s) = -(s * s) := Int.mul_neg s s
  rw [hneg]
  omega

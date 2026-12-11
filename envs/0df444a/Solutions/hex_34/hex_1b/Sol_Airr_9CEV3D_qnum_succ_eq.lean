-- Prove2me | solution 1 for Airr_9CEV3D.qnum_succ_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:52:48.046683+00:00
-- url     : https://prove2.me/submissions/14c601a5-3677-44d8-aa02-26d37769f9f4

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (q m : Nat) : qnum q (m + 1) = q * qnum q m + 1 := by
  simp only [qnum]; rw [Nat.mul_comm]

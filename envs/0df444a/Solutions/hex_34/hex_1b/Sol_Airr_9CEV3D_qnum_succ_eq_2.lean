-- Prove2me | solution 2 for Airr_9CEV3D.qnum_succ_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:57:14.138384+00:00
-- url     : https://prove2.me/submissions/02bdd67b-e099-4708-9249-e4e92c9d12c6

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (q m : Nat) : qnum q (m + 1) = q * qnum q m + 1 := by
  change qnum q m * q + 1 = q * qnum q m + 1
  rw [Nat.mul_comm]

-- Prove2me | solution 2 for Airr_9CEV3D.grassmann_k2_theta1_equiv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:57:25.697001+00:00
-- url     : https://prove2.me/submissions/ad859d91-fe62-46e9-930f-cdbea39d11f9

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D
import Theorems.hex_34.hex_1b.Thm_Airr_9CEV3D_qnum_succ_eq

open Airr_9CEV3D

theorem solution (q n : Nat) (hn : 3 ≤ n) :
    q * qnum q (n - 2) + 1 - q = q * q * qnum q (n - 3) + 1 := by
  have hsub : n - 2 = (n - 3) + 1 := by omega
  rw [hsub, qnum_succ_eq]
  have hmul : q * (q * qnum q (n - 3) + 1) = q * q * qnum q (n - 3) + q := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  rw [hmul]
  omega

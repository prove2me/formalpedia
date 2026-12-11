-- Prove2me | solution 1 for Airr_9CEV3D.grassmann_k2_theta1_equiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:56:14.247438+00:00
-- url     : https://prove2.me/submissions/a2687bf3-e469-431b-9c51-510482ec3df2

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (q n : Nat) (hn : 3 ≤ n) :
    q * qnum q (n - 2) + 1 - q = q * q * qnum q (n - 3) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 2 = m + 1 := by omega
  have e2 : m + 3 - 3 = m := by omega
  rw [e1, e2]
  show q * (qnum q m * q + 1) + 1 - q = _
  have h : q * (qnum q m * q + 1) = q * q * qnum q m + q := by
    rw [Nat.mul_add, Nat.mul_one]; congr 1; ac_rfl
  omega

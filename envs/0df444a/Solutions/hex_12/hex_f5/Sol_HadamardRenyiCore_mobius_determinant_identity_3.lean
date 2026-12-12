-- Prove2me | solution 3 for HadamardRenyiCore.mobius_determinant_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:02:52.203777+00:00
-- url     : https://prove2.me/submissions/335ad00b-b2e3-4651-9030-d943d9bb8af6

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0
import Theorems.hex_1a.hex_75.Thm_HadamardRenyiCore_expand_sq_sub
import Theorems.hex_40.hex_a9.Thm_HadamardRenyiCore_mul_swap_mid
import Theorems.hex_0f.hex_fb.Thm_HadamardRenyiCore_sq_mul_sq

open HadamardRenyiCore

theorem solution (s p q : Int) :
    let t := s * p - q
    (s * s) * (2 * (s * p) - q) * q * (q * q + p * p)
      - ((s * s) * (s * s) * (p * p) * (q * q) + 4 * ((s * s) * (p * p) * (q * q))
         - 4 * ((s * p) * q * (q * q)) + (q * q) * (q * q))
    = -((t * t) * ((s * s) * (q * q) - 2 * ((s * p) * q) + q * q)) := by
  dsimp only
  have hsp2 : (s * s) * (p * p) = (s * p) * (s * p) := sq_mul_sq s p
  have hL1 : (s * s) * (2 * (s * p) - q) * q * (q * q + p * p) =
      (2 * ((s * p) * q) - q * q) * ((s * s) * (q * q) + (s * p) * (s * p)) := by
    have hq : (2 * (s * p) - q) * q = 2 * ((s * p) * q) - q * q := by
      rw [Int.sub_mul, Int.mul_assoc 2 (s * p) q]
    calc (s * s) * (2 * (s * p) - q) * q * (q * q + p * p)
        = ((2 * (s * p) - q) * q) * ((s * s) * (q * q + p * p)) := by
            rw [Int.mul_assoc (s * s) (2 * (s * p) - q) q, Int.mul_comm (s * s) _, Int.mul_assoc]
      _ = (2 * ((s * p) * q) - q * q) * ((s * s) * (q * q) + (s * s) * (p * p)) := by
            rw [hq, Int.mul_add]
      _ = (2 * ((s * p) * q) - q * q) * ((s * s) * (q * q) + (s * p) * (s * p)) := by rw [hsp2]
  have hL2 : (s * s) * (s * s) * (p * p) * (q * q) = (s * s) * ((s * p) * (s * p)) * (q * q) := by
    rw [Int.mul_assoc (s * s) (s * s) (p * p), hsp2]
  rw [hL1, hL2, hsp2]
  -- Abstract over A = s*p, S = s*s, Q = q*q (using Q = q*q only in (2Aq)^2 = 4 A^2 Q)
  have hcore : ∀ (A S qv : Int),
      let Q := qv * qv
      (2 * (A * qv) - Q) * (S * Q + A * A)
        - (S * (A * A) * Q + 4 * ((A * A) * Q) - 4 * (A * qv * Q) + Q * Q)
      = -(((A - qv) * (A - qv)) * (S * Q - 2 * (A * qv) + Q)) := by
    intro A S qv
    dsimp only
    rw [expand_sq_sub A qv]
    -- Expand LHS_1
    have eL : (2 * (A * qv) - qv * qv) * (S * (qv * qv) + A * A) =
        2 * (S * (A * qv) * (qv * qv)) + 2 * ((A * A) * (A * qv))
        - S * (qv * qv) * (qv * qv) - (A * A) * (qv * qv) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have c1 : 2 * (A * qv) * (S * (qv * qv)) = 2 * (S * (A * qv) * (qv * qv)) := by
        rw [Int.mul_assoc 2 (A * qv) (S * (qv * qv)), Int.mul_left_comm (A * qv) S (qv * qv)]
        rw [← Int.mul_assoc S (A * qv) (qv * qv)]
      have c2 : 2 * (A * qv) * (A * A) = 2 * ((A * A) * (A * qv)) := by
        rw [Int.mul_assoc 2 (A * qv) (A * A), Int.mul_comm (A * qv) (A * A)]
      have c3 : (qv * qv) * (S * (qv * qv)) = S * (qv * qv) * (qv * qv) := by
        rw [Int.mul_comm (qv * qv) (S * (qv * qv))]
      have c4 : (qv * qv) * (A * A) = (A * A) * (qv * qv) := Int.mul_comm _ _
      rw [c1, c2, c3, c4]; omega
    -- Expand RHS
    have eR : (A * A - 2 * (A * qv) + qv * qv) * (S * (qv * qv) - 2 * (A * qv) + qv * qv) =
        S * (A * A) * (qv * qv) - 2 * ((A * A) * (A * qv)) + 5 * ((A * A) * (qv * qv))
        - 2 * (S * (A * qv) * (qv * qv)) + S * (qv * qv) * (qv * qv)
        - 4 * ((A * qv) * (qv * qv)) + (qv * qv) * (qv * qv) := by
      rw [Int.add_mul, Int.sub_mul]
      repeat rw [Int.mul_add]
      repeat rw [Int.mul_sub]
      have p1 : (A * A) * (S * (qv * qv)) = S * (A * A) * (qv * qv) := by
        rw [Int.mul_left_comm (A * A) S (qv * qv), ← Int.mul_assoc S (A * A) (qv * qv)]
      have p2 : (A * A) * (2 * (A * qv)) = 2 * ((A * A) * (A * qv)) := by
        rw [Int.mul_left_comm (A * A) 2 (A * qv)]
      have p3 : 2 * (A * qv) * (S * (qv * qv)) = 2 * (S * (A * qv) * (qv * qv)) := by
        rw [Int.mul_assoc 2 (A * qv) (S * (qv * qv)), Int.mul_left_comm (A * qv) S (qv * qv)]
        rw [← Int.mul_assoc S (A * qv) (qv * qv)]
      have p4 : 2 * (A * qv) * (2 * (A * qv)) = 4 * ((A * A) * (qv * qv)) := by
        calc (2 * (A * qv)) * (2 * (A * qv))
            = (2 * 2) * ((A * qv) * (A * qv)) := mul_swap_mid 2 (A * qv) 2 (A * qv)
          _ = 4 * ((A * A) * (qv * qv)) := by rw [← sq_mul_sq A qv]; rfl
      have p5 : (qv * qv) * (S * (qv * qv)) = S * (qv * qv) * (qv * qv) := by
        rw [Int.mul_comm (qv * qv) (S * (qv * qv))]
      have p6 : (qv * qv) * (2 * (A * qv)) = 2 * ((A * qv) * (qv * qv)) := by
        rw [Int.mul_comm (qv * qv) (2 * (A * qv)), Int.mul_assoc 2 (A * qv) (qv * qv)]
      have p7 : 2 * (A * qv) * (qv * qv) = 2 * ((A * qv) * (qv * qv)) := Int.mul_assoc 2 (A * qv) (qv * qv)
      rw [p1, p2, p3, p4, p5, p6, p7]
      omega
    rw [eL, eR]
    omega
  exact hcore (s * p) (s * s) q

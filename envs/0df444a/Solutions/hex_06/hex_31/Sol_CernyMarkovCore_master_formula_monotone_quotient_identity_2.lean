-- Prove2me | solution 2 for CernyMarkovCore.master_formula_monotone_quotient_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:38:57.699269+00:00
-- url     : https://prove2.me/submissions/2f70db48-c89f-446b-ab3f-3c6643b66db3

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE
import Theorems.hex_c0.hex_66.Thm_CernyMarkovCore_binom3_pascal

open CernyMarkovCore

theorem solution (m d p Q : Int) :
    masterPoly6 m d p Q - masterPoly6 (m - 1) (d + 1) p Q
    = 3 * (Q - p) * monotoneQuot2 m d p Q := by
  dsimp only [masterPoly6, monotoneQuot2, binom3x6, binom2x2]
  have a1 : m + 1 - 1 = m := by omega
  have a2 : m + 1 - 2 = m - 1 := by omega
  have a3 : m - 1 + 1 = m := by omega
  have a6 : d + 2 - 1 = d + 1 := by omega
  have a7 : d + 2 - 2 = d := by omega
  have a8 : d + 1 + 2 = d + 3 := by omega
  have a9 : d + 3 - 1 = d + 2 := by omega
  have a10 : d + 3 - 2 = d + 1 := by omega
  rw [a1, a2, a3, a6, a7, a8, a9, a10]
  -- Match coefficients of Q^3, p*Q^2, p^2*Q, p^3!
  have kQ3 : (m + 1) * m * (m - 1) - m * (m - 1) * (m - 2) = 3 * (m * (m - 1)) := by
    have := binom3_pascal m
    dsimp only [binom3x6, binom2x2] at this
    have z1 : m + 1 - 1 = m := by omega
    have z2 : m + 1 - 2 = m - 1 := by omega
    rw [z1, z2] at this
    exact this
  have kp3 : (d + 2) * (d + 1) * d - (d + 3) * (d + 2) * (d + 1) = -(3 * ((d + 2) * (d + 1))) := by
    have := binom3_pascal (d + 2)
    dsimp only [binom3x6, binom2x2] at this
    have z1 : d + 2 + 1 = d + 3 := by omega
    have z2 : d + 3 - 1 = d + 2 := by omega
    have z3 : d + 3 - 2 = d + 1 := by omega
    have z4 : d + 2 - 1 = d + 1 := by omega
    have z5 : d + 2 - 2 = d := by omega
    rw [z1, z2, z3, z4, z5] at this
    omega
  have kpQ2 : (m * (m - 1) + d * (m * m + 1)) - ((m - 1) * (m - 1 - 1) + (d + 1) * ((m - 1) * (m - 1) + 1))
      = (2 * m * (d + 2) - (m + d + 4)) - m * (m - 1) := by
    have s1 : m - 1 - 1 = m - 2 := by omega
    rw [s1]
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
    have u1 : d * (m * m) = m * m * d := Int.mul_comm _ _
    have u2 : d * m = m * d := Int.mul_comm _ _
    have u3 : 2 * m * d = 2 * (m * d) := Int.mul_assoc _ _ _
    rw [u1, u2, u3]
    omega
  have kp2Q : (m * (d * d + 2 * d + 2) - d) - ((m - 1) * ((d + 1) * (d + 1) + 2 * (d + 1) + 2) - (d + 1))
      = (d + 2) * (d + 1) - (2 * m * (d + 2) - (m + d + 4)) := by
    simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_one, Int.one_mul]
    have u1 : m * (d * d) = m * d * d := (Int.mul_assoc m d d).symm
    have u2 : m * (2 * d) = 2 * (m * d) := by
      rw [← Int.mul_assoc, Int.mul_comm m 2, Int.mul_assoc]
    have u3 : 2 * m * d = 2 * (m * d) := Int.mul_assoc _ _ _
    rw [u1, u2, u3]
    omega
  -- Now recombine both sides by coefficients of Q^3, p*Q^2, p^2*Q, p^3!
  have lhs_eq :
      ((m + 1) * m * (m - 1) * Q * Q * Q
       + 3 * (m * (m - 1) + d * (m * m + 1)) * p * Q * Q
       + 3 * (m * (d * d + 2 * d + 2) - d) * p * p * Q
       + (d + 2) * (d + 1) * d * p * p * p)
      - (m * (m - 1) * (m - 2) * Q * Q * Q
         + 3 * ((m - 1) * (m - 1 - 1) + (d + 1) * ((m - 1) * (m - 1) + 1)) * p * Q * Q
         + 3 * ((m - 1) * ((d + 1) * (d + 1) + 2 * (d + 1) + 2) - (d + 1)) * p * p * Q
         + (d + 3) * (d + 2) * (d + 1) * p * p * p)
      = 3 * (m * (m - 1)) * Q * Q * Q
        + 3 * ((2 * m * (d + 2) - (m + d + 4)) - m * (m - 1)) * p * Q * Q
        + 3 * ((d + 2) * (d + 1) - (2 * m * (d + 2) - (m + d + 4))) * p * p * Q
        + (-(3 * ((d + 2) * (d + 1)))) * p * p * p := by
    rw [← kQ3, ← kpQ2, ← kp2Q, ← kp3]
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  rw [lhs_eq]
  generalize m * (m - 1) = C0
  generalize 2 * m * (d + 2) - (m + d + 4) = C1
  generalize (d + 2) * (d + 1) = C2
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.neg_mul]
  have e1 : 3 * Q * (C0 * Q * Q) = 3 * C0 * Q * Q * Q := by
    calc 3 * Q * (C0 * Q * Q) = (3 * Q * C0) * Q * Q := by simp only [Int.mul_assoc]
      _ = 3 * C0 * Q * Q * Q := by
          have : 3 * Q * C0 = 3 * C0 * Q := by rw [Int.mul_assoc, Int.mul_comm Q C0, ← Int.mul_assoc]
          rw [this]
  have e2 : 3 * Q * (C1 * p * Q) = 3 * C1 * p * Q * Q := by
    calc 3 * Q * (C1 * p * Q) = (3 * Q * (C1 * p)) * Q := by simp only [Int.mul_assoc]
      _ = 3 * C1 * p * Q * Q := by
          have : 3 * Q * (C1 * p) = 3 * C1 * p * Q := by
            rw [Int.mul_assoc 3 Q, Int.mul_comm Q (C1 * p), ← Int.mul_assoc, ← Int.mul_assoc]
          rw [this]
  have e3 : 3 * Q * (C2 * p * p) = 3 * C2 * p * p * Q := by
    rw [Int.mul_assoc 3 Q, Int.mul_comm Q (C2 * p * p), ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
  have e4 : 3 * p * (C0 * Q * Q) = 3 * C0 * p * Q * Q := by
    calc 3 * p * (C0 * Q * Q) = (3 * p * C0) * Q * Q := by simp only [Int.mul_assoc]
      _ = 3 * C0 * p * Q * Q := by
          have : 3 * p * C0 = 3 * C0 * p := by rw [Int.mul_assoc, Int.mul_comm p C0, ← Int.mul_assoc]
          rw [this]
  have e5 : 3 * p * (C1 * p * Q) = 3 * C1 * p * p * Q := by
    calc 3 * p * (C1 * p * Q) = (3 * p * C1 * p) * Q := by simp only [Int.mul_assoc]
      _ = 3 * C1 * p * p * Q := by
          have : 3 * p * C1 = 3 * C1 * p := by rw [Int.mul_assoc, Int.mul_comm p C1, ← Int.mul_assoc]
          rw [this]
  have e6 : 3 * p * (C2 * p * p) = 3 * C2 * p * p * p := by
    calc 3 * p * (C2 * p * p) = (3 * p * C2) * p * p := by simp only [Int.mul_assoc]
      _ = 3 * C2 * p * p * p := by
          have : 3 * p * C2 = 3 * C2 * p := by rw [Int.mul_assoc, Int.mul_comm p C2, ← Int.mul_assoc]
          rw [this]
  rw [e1, e2, e3, e4, e5, e6]
  omega

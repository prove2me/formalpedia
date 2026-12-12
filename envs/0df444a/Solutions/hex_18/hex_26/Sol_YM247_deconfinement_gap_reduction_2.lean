-- Prove2me | solution 2 for YM247.deconfinement_gap_reduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:23:02.620283+00:00
-- url     : https://prove2.me/submissions/47e49f19-86c0-4ca2-b546-ce1882d031a7

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1
import Theorems.hex_0d.hex_7b.Thm_YM247_int_sq_nonneg

set_option maxRecDepth 200000
open YM247

theorem solution (betaF gamma Q r s : Int) (hg : 0 ≤ gamma) :
    (betaF - 2 * gamma) * Q * (Q - r) ≤
      (betaF - gamma) * (Q * Q) - (betaF * Q * r - gamma * (r * r + s * s)) := by
  have hs : 0 ≤ s * s := int_sq_nonneg s
  have hsq : 0 ≤ (Q - r) * (Q - r) := int_sq_nonneg (Q - r)
  have hexp : (Q - r) * (Q - r) = Q * Q - 2 * (Q * r) + r * r := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have : r * Q = Q * r := Int.mul_comm r Q
    omega
  have hpos : 0 ≤ Q * Q - 2 * (Q * r) + r * r + s * s := by omega
  have hmul : 0 ≤ gamma * (Q * Q - 2 * (Q * r) + r * r + s * s) :=
    Int.mul_nonneg hg hpos
  have eLHS : (betaF - 2 * gamma) * Q * (Q - r)
      = betaF * (Q * Q) - betaF * Q * r - 2 * (gamma * (Q * Q)) + 2 * (gamma * (Q * r)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.sub_mul, Int.sub_mul]
    have c1 : betaF * Q * Q = betaF * (Q * Q) := Int.mul_assoc betaF Q Q
    have c2 : 2 * gamma * Q * Q = 2 * (gamma * (Q * Q)) := by
      rw [Int.mul_assoc 2 gamma Q, Int.mul_assoc 2 (gamma * Q) Q, Int.mul_assoc gamma Q Q]
    have c3 : 2 * gamma * Q * r = 2 * (gamma * (Q * r)) := by
      rw [Int.mul_assoc 2 gamma Q, Int.mul_assoc 2 (gamma * Q) r, Int.mul_assoc gamma Q r]
    rw [c1, c2, c3]
    omega
  have eRHS : (betaF - gamma) * (Q * Q) - (betaF * Q * r - gamma * (r * r + s * s))
      = betaF * (Q * Q) - betaF * Q * r - gamma * (Q * Q) + gamma * (r * r) + gamma * (s * s) := by
    rw [Int.sub_mul, Int.mul_add]
    omega
  have eDiff : gamma * (Q * Q - 2 * (Q * r) + r * r + s * s)
      = gamma * (Q * Q) - 2 * (gamma * (Q * r)) + gamma * (r * r) + gamma * (s * s) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_sub]
    have c3 : gamma * (2 * (Q * r)) = 2 * (gamma * (Q * r)) := by
      rw [← Int.mul_assoc gamma 2 (Q * r), Int.mul_comm gamma 2, Int.mul_assoc 2 gamma (Q * r)]
    rw [c3]
  omega

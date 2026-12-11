-- Prove2me | solution 1 for SchurWeylQmc.qmc3_case_weyl_boundary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:07:33.92221+00:00
-- url     : https://prove2.me/submissions/8a79d5ae-8575-4ec0-ae1e-0ffae35d8773

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution
    (m1 m2 n1 n2 l1 l2 l3 : Int)
    (hm : m1 ≥ m2 ∧ m2 ≥ 0) (hn : n1 ≥ n2 ∧ n2 ≥ 0)
    (_hl : l1 ≥ l2 ∧ l2 ≥ l3 ∧ l3 ≥ 0)
    (hsum : l1 + l2 + l3 = m1 + m2 + n1 + n2)
    (hab : m1 + m2 ≥ n1 + n2)
    (hdom : l1 ≥ m1 ∧ l1 ≥ n1)
    (hweyl : l3 = m2 + n2) :
    qmc3Gain2 m1 m2 0 n1 n2 0 l1 l2 l3 ≤ 2 * (m1 + m2) := by
  have hl2 : l2 = m1 + n1 - l1 := by omega
  have hid : 2 * (m1 + m2) - qmc3Gain2 m1 m2 0 n1 n2 0 l1 l2 l3
      = 2 * (l1 - n1) * (l1 - m1 + 1) + 2 * n2 * (m2 - 1) := by
    unfold qmc3Gain2 c2_3
    rw [hweyl, hl2]
    grind
  have hprod1 : 0 ≤ 2 * (l1 - n1) * (l1 - m1 + 1) :=
    Int.mul_nonneg (by omega) (by omega)
  by_cases hm2 : m2 ≥ 1
  · have hprod2 : 0 ≤ 2 * n2 * (m2 - 1) := Int.mul_nonneg (by omega) (by omega)
    omega
  · have hm20 : m2 = 0 := by omega
    have hid0 : 2 * (m1 + m2) - qmc3Gain2 m1 m2 0 n1 n2 0 l1 l2 l3
        = 2 * (l1 - (n1 + n2)) + 2 * (l1 - m1) * (l1 - n1) := by
      rw [hid, hm20]; grind
    have hprod3 : 0 ≤ 2 * (l1 - m1) * (l1 - n1) := Int.mul_nonneg (by omega) (by omega)
    omega

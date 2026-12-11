-- Prove2me | solution 1 for SchurWeylQmc.qmc3_two_row_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:08:57.710114+00:00
-- url     : https://prove2.me/submissions/ab3e4389-36fe-447e-bc78-66c2e7560ff3

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0
import Theorems.hex_82.hex_0e.Thm_SchurWeylQmc_greedy_shift_2_to_1
import Theorems.hex_c0.hex_6a.Thm_SchurWeylQmc_qmc3_case_both_eq_l1
import Theorems.hex_46.hex_ef.Thm_SchurWeylQmc_qmc3_case_m1_eq_l1_n2_zero
import Theorems.hex_86.hex_ab.Thm_SchurWeylQmc_qmc3_case_n1_eq_l1_m2_zero
import Theorems.hex_20.hex_8c.Thm_SchurWeylQmc_qmc3_case_weyl_boundary

open SchurWeylQmc

theorem solution
    (m1 m2 n1 n2 l1 l2 l3 : Int)
    (hm : m1 ≥ m2 ∧ m2 ≥ 0) (hn : n1 ≥ n2 ∧ n2 ≥ 0)
    (hl : l1 ≥ l2 ∧ l2 ≥ l3 ∧ l3 ≥ 0)
    (hsum : l1 + l2 + l3 = m1 + m2 + n1 + n2)
    (hab : m1 + m2 ≥ n1 + n2)
    (hdom : l1 ≥ m1 ∧ l1 ≥ n1)
    (hweyl : l3 ≤ m2 + n2 ∧ l3 ≤ n1 + n2) :
    qmc3Gain2 m1 m2 0 n1 n2 0 l1 l2 l3 ≤ 2 * (m1 + m2) := by
  -- Push as much as possible from m2 -> m1 (bounded by l1 - m1 and m2 + n2 - l3)
  let s : Int := min (min (l1 - m1) m2) (m2 + n2 - l3)
  have hs0 : 0 ≤ s := by omega
  have hstep1 : c2_3 m1 m2 0 ≤ c2_3 (m1 + s) (m2 - s) 0 :=
    greedy_shift_2_to_1 m1 m2 0 s hm.1 hs0
  -- Then push as much as possible from n2 -> n1 (bounded by l1 - n1 and (m2 - s) + n2 - l3)
  let t : Int := min (min (l1 - n1) n2) ((m2 - s) + n2 - l3)
  have ht0 : 0 ≤ t := by omega
  have hstep2 : c2_3 n1 n2 0 ≤ c2_3 (n1 + t) (n2 - t) 0 :=
    greedy_shift_2_to_1 n1 n2 0 t hn.1 ht0
  have hmono : qmc3Gain2 m1 m2 0 n1 n2 0 l1 l2 l3
      ≤ qmc3Gain2 (m1 + s) (m2 - s) 0 (n1 + t) (n2 - t) 0 l1 l2 l3 := by
    unfold qmc3Gain2; omega
  have hbound : qmc3Gain2 (m1 + s) (m2 - s) 0 (n1 + t) (n2 - t) 0 l1 l2 l3 ≤ 2 * (m1 + m2) := by
    by_cases hw : l3 = (m2 - s) + (n2 - t)
    · have h := qmc3_case_weyl_boundary (m1 + s) (m2 - s) (n1 + t) (n2 - t) l1 l2 l3
        (by omega) (by omega) hl (by omega) (by omega) (by omega) hw
      omega
    · -- Otherwise BOTH s and t hit their (l1 - x1) or x2 boundary!
      by_cases hm2z : m2 - s = 0
      · by_cases hn2z : n2 - t = 0
        · -- l3 <= 0 -> l3 = 0, handled by weyl boundary!
          have hl3z : l3 = 0 := by omega
          have h := qmc3_case_weyl_boundary (m1 + s) (m2 - s) (n1 + t) (n2 - t) l1 l2 l3
            (by omega) (by omega) hl (by omega) (by omega) (by omega) (by omega)
          omega
        · -- m2 - s = 0 and n1 + t = l1
          have hn1l : n1 + t = l1 := by omega
          rw [hm2z, hn1l]
          have h := qmc3_case_n1_eq_l1_m2_zero (m1 + s) (n2 - t) l1 l2 l3
            (by omega) (by omega) hl (by omega) (by omega) (by omega)
          omega
      · -- m1 + s = l1
        have hm1l : m1 + s = l1 := by omega
        by_cases hn2z : n2 - t = 0
        · rw [hm1l, hn2z]
          have h := qmc3_case_m1_eq_l1_n2_zero (m2 - s) (n1 + t) l1 l2 l3
            (by omega) (by omega) hl (by omega) (by omega) (by omega)
          omega
        · have hn1l : n1 + t = l1 := by omega
          rw [hm1l, hn1l]
          have h := qmc3_case_both_eq_l1 (m2 - s) (n2 - t) l1 l2 l3
            (by omega) (by omega) hl (by omega) (by omega) (by omega)
          omega
  omega

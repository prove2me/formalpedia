-- Prove2me | solution 1 for WignerMomentMagic.T08_cauchy_schwarz_finite_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:52:33.223414+00:00
-- url     : https://prove2.me/submissions/7f238cf8-98d1-45e2-bbcc-e56c953d34b6

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Theorems.hex_a5.hex_e0.Thm_WignerMomentMagic_sq_nonneg

open WignerMomentMagic

theorem solution (as bs : List Int) (hlen : as.length = bs.length) :
    dotProd as bs * dotProd as bs ≤ sumSq as * sumSq bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => decide
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ih' := ih bs hlen
      simp only [dotProd, sumSq]
      have haux : ∀ (u v : List Int), u.length = v.length →
          0 ≤ b * b * sumSq u - 2 * a * b * dotProd u v + a * a * sumSq v := by
        intro u
        induction u with
        | nil =>
          intro v hv
          cases v with
          | nil => simp [sumSq, dotProd]
          | cons _ _ => simp at hv
        | cons x xs ihu =>
          intro v hv
          cases v with
          | nil => simp at hv
          | cons y ys =>
            simp only [List.length_cons, Nat.succ.injEq] at hv
            have hrest := ihu ys hv
            simp only [sumSq, dotProd]
            have hsq := sq_nonneg (b * x - a * y)
            have hexp : (b * x - a * y) * (b * x - a * y)
                = b * b * (x * x) - 2 * a * b * (x * y) + a * a * (y * y) := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
              have p1 : b * x * (b * x) = b * b * (x * x) := by
                rw [Int.mul_assoc b x (b * x), Int.mul_left_comm x b x, ← Int.mul_assoc b b (x * x)]
              have p2 : a * y * (a * y) = a * a * (y * y) := by
                rw [Int.mul_assoc a y (a * y), Int.mul_left_comm y a y, ← Int.mul_assoc a a (y * y)]
              have p3 : b * x * (a * y) = a * b * (x * y) := by
                rw [Int.mul_assoc b x (a * y), Int.mul_left_comm x a y, ← Int.mul_assoc b a (x * y), Int.mul_comm b a]
              have p4 : a * y * (b * x) = a * b * (x * y) := by
                rw [Int.mul_assoc a y (b * x), Int.mul_left_comm y b x, Int.mul_comm y x, ← Int.mul_assoc a b (x * y)]
              have p5 : 2 * a * b * (x * y) = 2 * (a * b * (x * y)) := by
                rw [Int.mul_assoc 2 a b, Int.mul_assoc 2 (a * b) (x * y)]
              rw [p1, p2, p3, p4, p5]
              omega
            rw [Int.mul_add, Int.mul_add, Int.mul_add]
            omega
      have hcross := haux as bs hlen
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
      have h1 : a * b * (a * b) = a * a * (b * b) := by
        rw [Int.mul_assoc a b (a * b), Int.mul_left_comm b a b, ← Int.mul_assoc a a (b * b)]
      have h3 : dotProd as bs * (a * b) = a * b * dotProd as bs := Int.mul_comm _ _
      have h4 : sumSq as * (b * b) = b * b * sumSq as := Int.mul_comm _ _
      have h5 : 2 * a * b * dotProd as bs = 2 * (a * b * dotProd as bs) := by
        rw [Int.mul_assoc 2 a b, Int.mul_assoc 2 (a * b) (dotProd as bs)]
      rw [h1, h3, h4]
      rw [h5] at hcross
      omega

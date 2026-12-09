-- Prove2me | solution 1 for MagneticBrouwerK43.thm3_middle_tail_and_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:19:55.877384+00:00
-- url     : https://prove2.me/submissions/5f21aee7-8704-4df0-8d00-c2ed729f2f5f

import Theorems.hex_05.hex_d2.Thm_MagneticBrouwerK43_sq_nonneg_int

open MagneticBrouwerK43

theorem solution (u v w p q : Int)
    (hp : 0 ≤ p) (hpq : 2 * p ≤ q) :
    (0 ≤ u * u * u * u - 8 * (u * u * u) + 432) ∧
    (0 ≤ 256 * (v * v * v * v) - 256 * (v * v * v) + 27) ∧
    (0 ≤ w * w - 8 * w + 16) ∧
    (27 * (q * q * q * q) ≤ (3 * q + 2 * p) * (3 * q + 2 * p) * (3 * q + 2 * p) * (q - p)) := by
  have ha : 0 ≤ u * u * u * u - 8 * (u * u * u) + 432 := by
    have hfac : u * u * u * u - 8 * (u * u * u) + 432 =
        ((u - 6) * (u - 6)) * ((u + 2) * (u + 2) + 8) := by
      have ha1 : (u - 6) * (u - 6) = u * u - 12 * u + 36 := by
        simp only [Int.sub_mul, Int.mul_sub]; have : u * 6 = 6 * u := Int.mul_comm u 6; omega
      have ha2 : (u + 2) * (u + 2) + 8 = u * u + 4 * u + 12 := by
        simp only [Int.add_mul, Int.mul_add]; have : u * 2 = 2 * u := Int.mul_comm u 2; omega
      rw [ha1, ha2]
      simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_assoc]
      have e1 : u * (u * (4 * u)) = 4 * (u * (u * u)) := by
        rw [Int.mul_left_comm u 4, Int.mul_left_comm u 4]
      have e2 : u * (u * 12) = 12 * (u * u) := by
        rw [Int.mul_comm u 12, Int.mul_left_comm u 12]
      have e3 : u * (4 * u) = 4 * (u * u) := Int.mul_left_comm u 4 u
      have e4 : u * 12 = 12 * u := Int.mul_comm u 12
      omega
    rw [hfac]
    exact Int.mul_nonneg (sq_nonneg_int (u - 6)) (by have := sq_nonneg_int (u + 2); omega)
  have hb : 0 ≤ 256 * (v * v * v * v) - 256 * (v * v * v) + 27 := by
    have hfac : 256 * (v * v * v * v) - 256 * (v * v * v) + 27 =
        ((4 * v - 3) * (4 * v - 3)) * ((4 * v + 1) * (4 * v + 1) + 2) := by
      have hb1 : (4 * v - 3) * (4 * v - 3) = 16 * (v * v) - 24 * v + 9 := by
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
        have e1 : v * (4 * v) = 4 * (v * v) := Int.mul_left_comm v 4 v
        have e2 : v * 3 = 3 * v := Int.mul_comm v 3
        omega
      have hb2 : (4 * v + 1) * (4 * v + 1) + 2 = 16 * (v * v) + 8 * v + 3 := by
        simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
        have e1 : v * (4 * v) = 4 * (v * v) := Int.mul_left_comm v 4 v
        omega
      rw [hb1, hb2]
      simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_assoc]
      have e1 : v * (v * (16 * (v * v))) = 16 * (v * (v * (v * v))) := by
        rw [Int.mul_left_comm v 16, Int.mul_left_comm v 16]
      have e2 : v * (v * (8 * v)) = 8 * (v * (v * v)) := by
        rw [Int.mul_left_comm v 8, Int.mul_left_comm v 8]
      have e3 : v * (v * 3) = 3 * (v * v) := by
        rw [Int.mul_comm v 3, Int.mul_left_comm v 3]
      have e4 : v * (16 * (v * v)) = 16 * (v * (v * v)) := Int.mul_left_comm v 16 _
      have e5 : v * (8 * v) = 8 * (v * v) := Int.mul_left_comm v 8 v
      have e6 : v * 3 = 3 * v := Int.mul_comm v 3
      omega
    rw [hfac]
    exact Int.mul_nonneg (sq_nonneg_int (4 * v - 3)) (by have := sq_nonneg_int (4 * v + 1); omega)
  have hc : 0 ≤ w * w - 8 * w + 16 := by
    have hfac : w * w - 8 * w + 16 = (w - 4) * (w - 4) := by
      simp only [Int.sub_mul, Int.mul_sub]; have : w * 4 = 4 * w := Int.mul_comm w 4; omega
    rw [hfac]; exact sq_nonneg_int (w - 4)
  have hd : 27 * (q * q * q * q) ≤
      (3 * q + 2 * p) * (3 * q + 2 * p) * (3 * q + 2 * p) * (q - p) := by
    have hq_nonneg : 0 ≤ q := by omega
    have hd_nonneg : 0 ≤ q - 2 * p := by omega
    have hdiff : (3 * q + 2 * p) * (3 * q + 2 * p) * (3 * q + 2 * p) * (q - p) - 27 * (q * q * q * q) =
        p * (27 * (q * q * q) - 18 * (q * q * p) - 28 * (q * p * p) - 8 * (p * p * p)) := by
      have sq1 : (3 * q + 2 * p) * (3 * q + 2 * p) = 9 * (q * q) + 12 * (q * p) + 4 * (p * p) := by
        simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
        have e1 : q * (3 * q) = 3 * (q * q) := Int.mul_left_comm q 3 q
        have e2 : q * (2 * p) = 2 * (q * p) := Int.mul_left_comm q 2 p
        have e3 : p * (3 * q) = 3 * (q * p) := by rw [Int.mul_left_comm p 3 q, Int.mul_comm p q]
        have e4 : p * (2 * p) = 2 * (p * p) := Int.mul_left_comm p 2 p
        omega
      have cb1 : (9 * (q * q) + 12 * (q * p) + 4 * (p * p)) * (3 * q + 2 * p) =
          27 * (q * (q * q)) + 54 * (p * (q * q)) + 36 * (p * (p * q)) + 8 * (p * (p * p)) := by
        simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
        have e1 : q * (q * (3 * q)) = 3 * (q * (q * q)) := by
          rw [Int.mul_left_comm q 3, Int.mul_left_comm q 3]
        have e2 : q * (q * (2 * p)) = 2 * (p * (q * q)) := by
          rw [Int.mul_left_comm q 2, Int.mul_left_comm q 2, Int.mul_comm q p, Int.mul_left_comm q p]
        have e3 : q * (p * (3 * q)) = 3 * (p * (q * q)) := by
          rw [Int.mul_left_comm p 3, Int.mul_left_comm q 3, Int.mul_left_comm q p]
        have e4 : q * (p * (2 * p)) = 2 * (p * (p * q)) := by
          rw [Int.mul_left_comm p 2, Int.mul_left_comm q 2, Int.mul_left_comm q p, Int.mul_comm q p]
        have e5 : p * (p * (3 * q)) = 3 * (p * (p * q)) := by
          rw [Int.mul_left_comm p 3, Int.mul_left_comm p 3]
        have e6 : p * (p * (2 * p)) = 2 * (p * (p * p)) := by
          rw [Int.mul_left_comm p 2, Int.mul_left_comm p 2]
        omega
      rw [sq1, cb1]
      simp only [Int.mul_sub, Int.add_mul, Int.mul_assoc]
      have f1 : p * (q * (q * q)) = p * (q * (q * q)) := rfl
      have f2 : q * (q * (q * p)) = p * (q * (q * q)) := by
        rw [Int.mul_comm q p, Int.mul_left_comm q p, Int.mul_left_comm q p]
      have f3 : q * (q * (p * q)) = p * (q * (q * q)) := by
        rw [Int.mul_left_comm q p, Int.mul_left_comm q p]
      have f4 : q * (p * (q * q)) = p * (q * (q * q)) := Int.mul_left_comm q p _
      have f5 : p * (q * (q * p)) = p * (p * (q * q)) := by
        rw [Int.mul_comm q p, Int.mul_left_comm q p]
      have f6 : p * (p * (q * q)) = p * (p * (q * q)) := rfl
      have f7 : q * (p * (p * q)) = p * (p * (q * q)) := by
        rw [Int.mul_left_comm q p, Int.mul_left_comm q p]
      have f8 : q * (p * (p * p)) = p * (p * (p * q)) := by
        rw [Int.mul_left_comm q p, Int.mul_left_comm q p, Int.mul_comm q p]
      have f9 : p * (p * (q * p)) = p * (p * (p * q)) := by rw [Int.mul_comm q p]
      have f10 : p * (q * (p * p)) = p * (p * (p * q)) := by
        rw [Int.mul_left_comm q p, Int.mul_comm q p]
      have g1 : p * (27 * (q * (q * q))) = 27 * (p * (q * (q * q))) := Int.mul_left_comm p 27 _
      have g2 : p * (18 * (q * (q * p))) = 18 * (p * (p * (q * q))) := by
        rw [Int.mul_left_comm p 18, f5]
      have g3 : p * (28 * (q * (p * p))) = 28 * (p * (p * (p * q))) := by
        rw [Int.mul_left_comm p 28, f10]
      have g4 : p * (8 * (p * (p * p))) = 8 * (p * (p * (p * p))) := Int.mul_left_comm p 8 _
      omega
    have hqq : 0 ≤ q * q := sq_nonneg_int q
    have hqp : 0 ≤ q * p := Int.mul_nonneg hq_nonneg hp
    have hpp : 0 ≤ p * p := sq_nonneg_int p
    have b1 : 2 * (q * q * p) ≤ q * q * q := by
      have h := Int.mul_nonneg hqq hd_nonneg
      rw [Int.mul_sub] at h
      have : (q * q) * (2 * p) = 2 * (q * q * p) := Int.mul_left_comm (q * q) 2 p
      omega
    have b2 : 4 * (q * p * p) ≤ q * q * q := by
      have h1 : 2 * (q * p * p) ≤ q * q * p := by
        have h := Int.mul_nonneg hqp hd_nonneg
        rw [Int.mul_sub] at h
        have e1 : (q * p) * q = q * q * p := by rw [Int.mul_comm (q * p) q, ← Int.mul_assoc]
        have e2 : (q * p) * (2 * p) = 2 * (q * p * p) := Int.mul_left_comm (q * p) 2 p
        omega
      omega
    have b3 : 8 * (p * p * p) ≤ q * q * q := by
      have h1 : 2 * (p * p * p) ≤ q * p * p := by
        have h := Int.mul_nonneg hpp hd_nonneg
        rw [Int.mul_sub] at h
        have e1 : (p * p) * q = q * p * p := by rw [Int.mul_comm (p * p) q, Int.mul_assoc]
        have e2 : (p * p) * (2 * p) = 2 * (p * p * p) := Int.mul_left_comm (p * p) 2 p
        omega
      omega
    have hq3 : 0 ≤ q * q * q := Int.mul_nonneg hqq hq_nonneg
    have hcore : 0 ≤ 27 * (q * q * q) - 18 * (q * q * p) - 28 * (q * p * p) - 8 * (p * p * p) := by
      omega
    have hprod := Int.mul_nonneg hp hcore
    omega
  exact ⟨ha, hb, hc, hd⟩

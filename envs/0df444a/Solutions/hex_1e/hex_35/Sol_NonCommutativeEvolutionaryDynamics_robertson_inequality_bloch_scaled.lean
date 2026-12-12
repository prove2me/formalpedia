-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.robertson_inequality_bloch_scaled
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:44:50.440078+00:00
-- url     : https://prove2.me/submissions/a098bee5-47ce-4809-ad1b-90088c487717

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES
import Theorems.hex_aa.hex_a0.Thm_NonCommutativeEvolutionaryDynamics_int_sq_nonneg

open NonCommutativeEvolutionaryDynamics

theorem solution (N s Om x y z : Int)
    (hball : x * x + y * y + z * z ≤ N * N) :
    (2 * s * Om * y * N) * (2 * s * Om * y * N)
      ≤ (s * s * (N * N - z * z)) * (4 * Om * Om * (N * N - x * x)) := by
  have h1 : (N * N - z * z) * (N * N - x * x)
      = N * N * N * N - N * N * x * x - N * N * z * z + (x * z) * (x * z) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : z * z * (N * N) = N * N * z * z := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    have hb : z * z * (x * x) = (x * z) * (x * z) := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    have hc : N * N * (N * N) = N * N * N * N := by simp only [Int.mul_assoc]
    have hd : N * N * (x * x) = N * N * x * x := by simp only [Int.mul_assoc]
    rw [ha, hb, hc, hd]
    omega
  have hL : (s * s * (N * N - z * z)) * (4 * Om * Om * (N * N - x * x))
      = (4 * s * s * Om * Om) * (N * N * N * N - N * N * x * x - N * N * z * z + (x * z) * (x * z)) := by
    calc
      (s * s * (N * N - z * z)) * (4 * Om * Om * (N * N - x * x))
        = (4 * s * s * Om * Om) * ((N * N - z * z) * (N * N - x * x)) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (4 * s * s * Om * Om) * (N * N * N * N - N * N * x * x - N * N * z * z + (x * z) * (x * z)) := by
            rw [h1]
  have hR : (2 * s * Om * y * N) * (2 * s * Om * y * N)
      = (4 * s * s * Om * Om) * (N * N * y * y) := by
    have hn : (2 : Int) * 2 = 4 := by decide
    calc
      (2 * s * Om * y * N) * (2 * s * Om * y * N)
        = (2 * 2) * (s * s * Om * Om * (N * N * y * y)) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (4 * s * s * Om * Om) * (N * N * y * y) := by
            rw [hn]; simp only [Int.mul_assoc]
  have hdiff :
      (s * s * (N * N - z * z)) * (4 * Om * Om * (N * N - x * x))
      - (2 * s * Om * y * N) * (2 * s * Om * y * N)
      = (4 * s * s * Om * Om) * (N * N * (N * N - x * x - y * y - z * z) + (x * z) * (x * z)) := by
    rw [hL, hR, ← Int.mul_sub]
    congr 1
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have ha : N * N * (N * N) = N * N * N * N := by simp only [Int.mul_assoc]
    have hb : N * N * (x * x) = N * N * x * x := by simp only [Int.mul_assoc]
    have hc : N * N * (y * y) = N * N * y * y := by simp only [Int.mul_assoc]
    have hd : N * N * (z * z) = N * N * z * z := by simp only [Int.mul_assoc]
    rw [ha, hb, hc, hd]
    omega
  have hnonneg1 : 0 ≤ 4 * s * s * Om * Om := by
    have h4s : 0 ≤ 4 * (s * s) := Int.mul_nonneg (by omega) (int_sq_nonneg s)
    have h4so : 0 ≤ 4 * (s * s) * (Om * Om) := Int.mul_nonneg h4s (int_sq_nonneg Om)
    simpa only [Int.mul_assoc] using h4so
  have hnonneg2 : 0 ≤ N * N * (N * N - x * x - y * y - z * z) + (x * z) * (x * z) := by
    have hterm1 : 0 ≤ N * N * (N * N - x * x - y * y - z * z) :=
      Int.mul_nonneg (int_sq_nonneg N) (by omega)
    have hterm2 : 0 ≤ (x * z) * (x * z) := int_sq_nonneg (x * z)
    omega
  have hprod : 0 ≤ (4 * s * s * Om * Om) * (N * N * (N * N - x * x - y * y - z * z) + (x * z) * (x * z)) :=
    Int.mul_nonneg hnonneg1 hnonneg2
  omega

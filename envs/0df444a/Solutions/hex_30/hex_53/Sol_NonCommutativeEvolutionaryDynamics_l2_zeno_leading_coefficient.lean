-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.l2_zeno_leading_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:49:13.479585+00:00
-- url     : https://prove2.me/submissions/fdb985ea-eb76-441c-8939-7e0c7c4093f6

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution (s Om : Int) :
    let lam := 2 * s
    let coeff_gp3 := 48 * Om^2 * lam^2 - 64 * Om^2 * lam * s + 12 * lam^4 - 30 * lam^3 * s + 12 * lam^2 * s^2
    let deriv_gp4 := 4 * lam^2
    coeff_gp3 = deriv_gp4 * (4 * Om^2) := by
  dsimp only
  have e1 : 48 * Om^2 * (2 * s)^2 = 192 * (s * s * Om * Om) := by
    have hn : (48 : Int) * 4 = 192 := by decide
    have hsq : (2 * s)^2 = 4 * (s * s) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have h4 : (2 : Int) * 2 = 4 := by decide
      calc (2 * s) * (2 * s) = (2 * 2) * (s * s) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = 4 * (s * s) := by rw [h4]
    have ho : Om^2 = Om * Om := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [hsq, ho]
    calc 48 * (Om * Om) * (4 * (s * s)) = (48 * 4) * (s * s * Om * Om) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = 192 * (s * s * Om * Om) := by rw [hn]
  have e2 : 64 * Om^2 * (2 * s) * s = 128 * (s * s * Om * Om) := by
    have hn : (64 : Int) * 2 = 128 := by decide
    have ho : Om^2 = Om * Om := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [ho]
    calc 64 * (Om * Om) * (2 * s) * s = (64 * 2) * (s * s * Om * Om) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = 128 * (s * s * Om * Om) := by rw [hn]
  have e3 : 12 * (2 * s)^4 = 192 * (s * s * s * s) := by
    have hn : (12 : Int) * 2 * 2 * 2 * 2 = 192 := by decide
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    calc 12 * (2 * s * (2 * s) * (2 * s) * (2 * s))
        = (12 * 2 * 2 * 2 * 2) * (s * s * s * s) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = 192 * (s * s * s * s) := by rw [hn]
  have e4 : 30 * (2 * s)^3 * s = 240 * (s * s * s * s) := by
    have hn : (30 : Int) * 2 * 2 * 2 = 240 := by decide
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    calc 30 * (2 * s * (2 * s) * (2 * s)) * s
        = (30 * 2 * 2 * 2) * (s * s * s * s) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = 240 * (s * s * s * s) := by rw [hn]
  have e5 : 12 * (2 * s)^2 * s^2 = 48 * (s * s * s * s) := by
    have hn : (12 : Int) * 2 * 2 = 48 := by decide
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    calc 12 * (2 * s * (2 * s)) * (s * s)
        = (12 * 2 * 2) * (s * s * s * s) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = 48 * (s * s * s * s) := by rw [hn]
  have e6 : 4 * (2 * s)^2 * (4 * Om^2) = 64 * (s * s * Om * Om) := by
    have hn : (4 : Int) * 2 * 2 * 4 = 64 := by decide
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    calc 4 * (2 * s * (2 * s)) * (4 * (Om * Om))
        = (4 * 2 * 2 * 4) * (s * s * Om * Om) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = 64 * (s * s * Om * Om) := by rw [hn]
  rw [e1, e2, e3, e4, e5, e6]
  omega

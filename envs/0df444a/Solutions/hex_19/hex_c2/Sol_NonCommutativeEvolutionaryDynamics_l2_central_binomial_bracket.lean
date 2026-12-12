-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.l2_central_binomial_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:46:59.236954+00:00
-- url     : https://prove2.me/submissions/9f8bfd96-2e2a-4c84-8f89-b83694d51806

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution (s Om : Int) (hs : 0 < s) (hOm : 0 < Om) :
    Q2 (2 * s) (2 * Om) s < 0 ∧ 0 < Q2 s Om s := by
  constructor
  · dsimp [Q2]
    have ha : 4 * (2 * Om) * (2 * Om) * s = 16 * (Om * Om * s) := by
      have hn : (4 : Int) * 2 * 2 = 16 := by decide
      calc
        4 * (2 * Om) * (2 * Om) * s = (4 * 2 * 2) * (Om * Om * s) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 16 * (Om * Om * s) := by rw [hn]
    have hb : 2 * (2 * s) * (2 * Om) * (2 * Om) = 16 * (Om * Om * s) := by
      have hn : (2 : Int) * 2 * 2 * 2 = 16 := by decide
      calc
        2 * (2 * s) * (2 * Om) * (2 * Om) = (2 * 2 * 2 * 2) * (Om * Om * s) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 16 * (Om * Om * s) := by rw [hn]
    have hc : 2 * s * s * s = 2 * (s * s * s) := by simp only [Int.mul_assoc]
    rw [ha, hb, hc]
    have hpos : 0 < s * s * s := Int.mul_pos (Int.mul_pos hs hs) hs
    omega
  · dsimp [Q2]
    have hc : 4 * Om * Om * s = 4 * (s * Om * Om) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have hd : 2 * s * Om * Om = 2 * (s * Om * Om) := by simp only [Int.mul_assoc]
    rw [hc, hd]
    have hpos : 0 < s * (Om * Om) := Int.mul_pos hs (Int.mul_pos hOm hOm)
    have hpos' : 0 < s * Om * Om := by simpa only [Int.mul_assoc] using hpos
    omega

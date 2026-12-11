-- Prove2me | solution 1 for LeeHildebrand2026.ex1_sampled_unique
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:21:17.295585+00:00
-- url     : https://prove2.me/submissions/fc6da90d-b1f5-4b97-9bbc-b09df81ff6e3

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

open Finset LeeHildebrand2026

theorem solution (x y : Fin 4 → ℝ) :
    IsSampledNash ex1A ex1B {2, 3} {2, 3} x y ↔ x = ![0, 0, 0, 1] ∧ y = ![0, 0, 1, 0] := by
  constructor
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hxS, hyS, hA, hB⟩
    have hx_0 : x 0 = 0 := hxS 0 (by decide)
    have hx_1 : x 1 = 0 := hxS 1 (by decide)
    have hy_0 : y 0 = 0 := hyS 0 (by decide)
    have hy_1 : y 1 = 0 := hyS 1 (by decide)
    have hx2 := hx0 2
    have hx3 := hx0 3
    have hy2 := hy0 2
    have hy3 := hy0 3
    rw [Fin.sum_univ_four] at hx1 hy1
    -- deviation of player 1 to the pure strategy t3
    have hdevA := hA ![0, 0, 0, 1]
      ⟨by intro i; fin_cases i <;> simp, by simp [Fin.sum_univ_four]⟩
      (by intro i hi; fin_cases i <;> simp_all)
    -- deviation of player 2 to the pure strategy t2
    have hdevB := hB ![0, 0, 1, 0]
      ⟨by intro i; fin_cases i <;> simp, by simp [Fin.sum_univ_four]⟩
      (by intro i hi; fin_cases i <;> simp_all)
    simp only [payoff, ex1A, ex1B, Fin.sum_univ_four, hx_0, hx_1, hy_0, hy_1] at hdevA hdevB
    simp at hdevA hdevB
    have hx2z : x 2 = 0 := by nlinarith
    have hx3o : x 3 = 1 := by linarith
    have hy3z : y 3 = 0 := by
      rw [hx2z, hx3o] at hdevB
      nlinarith
    have hy2o : y 2 = 1 := by linarith
    constructor
    · ext i; fin_cases i <;> simp [hx_0, hx_1, hx2z, hx3o]
    · ext i; fin_cases i <;> simp [hy_0, hy_1, hy2o, hy3z]
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · simp [Fin.sum_univ_four]
    · intro i; fin_cases i <;> simp
    · simp [Fin.sum_univ_four]
    · intro i hi; fin_cases i <;> simp_all
    · intro i hi; fin_cases i <;> simp_all
    · rintro x' ⟨hx0, hx1⟩ hxS
      have h0 : x' 0 = 0 := hxS 0 (by decide)
      have h1 : x' 1 = 0 := hxS 1 (by decide)
      have h2 := hx0 2
      have h3 := hx0 3
      rw [Fin.sum_univ_four] at hx1
      simp only [payoff, ex1A, Fin.sum_univ_four, h0, h1]
      simp
      linarith
    · rintro y' ⟨hy0, hy1⟩ hyS
      have h0 : y' 0 = 0 := hyS 0 (by decide)
      have h1 : y' 1 = 0 := hyS 1 (by decide)
      have h2 := hy0 2
      have h3 := hy0 3
      rw [Fin.sum_univ_four] at hy1
      simp only [payoff, ex1B, Fin.sum_univ_four, h0, h1]
      simp
      linarith

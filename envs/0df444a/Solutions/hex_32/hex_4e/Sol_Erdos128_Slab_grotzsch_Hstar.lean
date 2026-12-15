-- Prove2me | solution 1 for Erdos128.Slab.grotzsch_Hstar
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:48:29.41734+00:00
-- url     : https://prove2.me/submissions/73f925c3-9c22-44d6-bd67-726f52d78744

import Mathlib
import Definitions.hex_94.hex_15.Def_E128_Grotzsch

open Erdos128
open Erdos128.Slab
open Finset
theorem solution (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 5 * a + 5 * b + c = 1) (hc6 : c ≤ 1 / 6)
    (hreg : 2 * b + 3 * c / 25 ≤ 7 / 50) :
    ∃ y : Fin 11 → ℝ,
      (∀ v, 0 ≤ y v ∧ y v ≤ (![a, a, a, a, a, b, b, b, b, b, c] : Fin 11 → ℝ) v) ∧
      ∑ v, y v = 1 / 2 ∧ edgeW grotzsch y ≤ 1 / 50 := by
  set t := 1 / 10 - 3 * c / 5 with ht
  have ht0 : 0 ≤ t := by linarith
  have hta : t ≤ a := by linarith
  refine ⟨![a, 0, a, t, 0, b, 0, b, 0, 0, c], fun v => ?_, ?_, ?_⟩
  · fin_cases v <;> simp [ha, hb, hc, ht0, hta]
  · simp [Fin.sum_univ_succ]; linarith
  · have hE : edgeW grotzsch ![a, 0, a, t, 0, b, 0, b, 0, 0, c] = t * (a + b) + 2 * b * c := by
      simp [edgeW, Fin.sum_univ_succ, grotzsch, grotzschEdges]
      ring
    rw [hE]
    have key : 1 / 50 - (t * (a + b) + 2 * b * c) = c * (7 / 50 - 2 * b - 3 * c / 25) := by
      rw [ht]
      have : a = (1 - 5 * b - c) / 5 := by linarith
      rw [this]; ring
    nlinarith [mul_nonneg hc (show (0 : ℝ) ≤ 7 / 50 - 2 * b - 3 * c / 25 by linarith)]

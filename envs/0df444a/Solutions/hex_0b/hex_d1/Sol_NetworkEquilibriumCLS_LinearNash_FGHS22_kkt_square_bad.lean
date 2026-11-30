-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.kkt_square_bad
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:42:32.645453+00:00
-- url     : https://prove2.me/submissions/1b3d103b-8ffd-4016-99b8-54d4117f162c

import Mathlib
import Definitions.hex_1c.hex_1a.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Grid
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS22

theorem cellIdx_spec_aux (N : ℕ) (hN : 1 ≤ N) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ N) :
    0 ≤ cellIdx N u ∧ cellIdx N u ≤ (N : ℤ) - 1 ∧
      0 ≤ u - cellIdx N u ∧ u - cellIdx N u ≤ 1 := by
  unfold cellIdx
  have hf0 : (0 : ℤ) ≤ ⌊u⌋ := Int.floor_nonneg.mpr h0
  have hfl : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
  have hfu : u < ⌊u⌋ + 1 := Int.lt_floor_add_one u
  have hNz : (1 : ℤ) ≤ N := by exact_mod_cast hN
  refine ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _), ?_, ?_⟩
  · by_cases h : ⌊u⌋ ≤ (N : ℤ) - 1
    · rw [min_eq_right h, max_eq_right hf0]; linarith
    · push Not at h
      rw [min_eq_left h.le, max_eq_right (by omega)]
      have hge : (N : ℤ) ≤ ⌊u⌋ := by omega
      have hge' : (N : ℝ) ≤ (⌊u⌋ : ℝ) := by exact_mod_cast hge
      push_cast; linarith
  · by_cases h : ⌊u⌋ ≤ (N : ℤ) - 1
    · rw [min_eq_right h, max_eq_right hf0]; linarith
    · push Not at h
      rw [min_eq_left h.le, max_eq_right (by omega)]
      push_cast; linarith

theorem solution (D : ℤ → ℤ → Corner) (N : ℕ) (hN : 1 ≤ N) (z : Fin 2 → ℝ) (ε : ℝ)
    (hε : ε ≤ 1 / 100)
    (hk : BoxSigns (fun i : Fin 2 => if i = 0 then gridFx D N (N * z 0) (N * z 1)
      else gridFy D N (N * z 0) (N * z 1)) z ε) :
    (∀ u : ℝ, 0 ≤ u → u ≤ N → 0 ≤ cellIdx N u ∧ cellIdx N u ≤ (N : ℤ) - 1 ∧
      0 ≤ u - cellIdx N u ∧ u - cellIdx N u ≤ 1) ∧
    (0 < z 0 → z 0 < 1 → 0 < z 1 → z 1 < 1 →
      ¬ (gridSq D (cellIdx N (N * z 0)) (cellIdx N (N * z 1))).Good) := by
  refine ⟨fun u h0 h1 => cellIdx_spec_aux N hN u h0 h1, ?_⟩
  intro a0 a1 b0 b1 hG
  obtain ⟨-, hs⟩ := hk
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨-, -, x0, x1⟩ := cellIdx_spec_aux N hN (N * z 0) (by positivity) (by nlinarith)
  obtain ⟨-, -, y0, y1⟩ := cellIdx_spec_aux N hN (N * z 1) (by positivity) (by nlinarith)
  rcases hG _ _ x0 x1 y0 y1 with h | h
  · obtain ⟨p, q⟩ := hs 0
    have hp := p a0
    have hq := q a1
    simp only [↓reduceIte] at hp hq
    unfold gridFx at hp hq
    rw [lt_abs] at h
    rcases h with h | h <;> linarith
  · obtain ⟨p, q⟩ := hs 1
    have hp := p b0
    have hq := q b1
    simp only [show (1 : Fin 2) ≠ 0 from by decide, if_false] at hp hq
    unfold gridFy at hp hq
    rw [lt_abs] at h
    rcases h with h | h <;> linarith

-- Prove2me | solution 1 for Kozyakin2026.example_unbounded
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:28:37.649768+00:00
-- url     : https://prove2.me/submissions/ca1b8643-bbe6-4a40-8cc8-bb1c7861e6fd

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib
open Kozyakin2026

theorem solution :
    ¬ Cond1 ({!![(2 : ℝ)]} : Set (Matrix (Fin 1) (Fin 1) ℝ)) {!![(1 : ℝ)]}
      (fun X => ‖X 0 0‖) := by
  intro h
  obtain ⟨B, hB, C, hC⟩ := h (fun _ => !![(2 : ℝ)]) (fun _ => rfl)
  have key : ∀ n, (segProd (fun _ => !![(2 : ℝ)]) B 0 n) 0 0 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp [segProd]
    | succ n ih =>
      have hb := hB (0 + n); simp only [Set.mem_singleton_iff] at hb
      rw [segProd, hb]
      simp [Matrix.mul_apply, ih]; ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have := hC n
  simp only [key] at this
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at this
  have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  linarith



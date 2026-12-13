-- Prove2me | solution 1 for ElliottHalberstam.bilinear_largeSieve_characters
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:03.790108+00:00
-- url     : https://prove2.me/submissions/8131bdfc-fcb8-443e-a022-4522e949bb8d

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters
import Theorems.hex_e3.hex_35.Thm_ElliottHalberstam_largeSieve_characters

open Finset
open ElliottHalberstam
open scoped Classical
theorem solution {Q : ℕ} (hQ : 1 ≤ Q) (K₀ N₀ : ℤ) (K N : ℕ)
    (a b : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ m ∈ range K, a m * χ ((K₀ + m : ℤ) : ZMod q)‖ *
            ‖∑ n ∈ range N, b n * χ ((N₀ + n : ℤ) : ZMod q)‖ ≤
      √(4 * K + 5 * (Q : ℝ) ^ 2 + 4) * √(4 * N + 5 * (Q : ℝ) ^ 2 + 4) *
        (√(∑ m ∈ range K, ‖a m‖ ^ 2) * √(∑ n ∈ range N, ‖b n‖ ^ 2)) := by
  set A : ∀ q : ℕ, DirichletCharacter ℂ q → ℝ := fun q χ ↦
    ‖∑ m ∈ range K, a m * χ ((K₀ + m : ℤ) : ZMod q)‖ with hA
  set B : ∀ q : ℕ, DirichletCharacter ℂ q → ℝ := fun q χ ↦
    ‖∑ n ∈ range N, b n * χ ((N₀ + n : ℤ) : ZMod q)‖ with hB
  set w : ℕ → ℝ := fun q ↦ (q : ℝ) / q.totient with hw
  have hw0 : ∀ q, 0 ≤ w q := fun q ↦ by positivity
  have hSA : ∀ q, 0 ≤ ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, A q χ ^ 2 :=
    fun q ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSB : ∀ q, 0 ≤ ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, B q χ ^ 2 :=
    fun q ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hLA := largeSieve_characters hQ K₀ K a
  have hLB := largeSieve_characters hQ N₀ N b
  calc ∑ q ∈ Icc 1 Q, w q * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, A q χ * B q χ
      ≤ ∑ q ∈ Icc 1 Q, √(w q * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, A q χ ^ 2) *
          √(w q * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, B q χ ^ 2) := by
        refine sum_le_sum fun q _ ↦ ?_
        rw [Real.sqrt_mul (hw0 q), Real.sqrt_mul (hw0 q), mul_mul_mul_comm,
          Real.mul_self_sqrt (hw0 q)]
        exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (hw0 q)
    _ ≤ √(∑ q ∈ Icc 1 Q, w q * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, A q χ ^ 2) *
          √(∑ q ∈ Icc 1 Q, w q * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, B q χ ^ 2) :=
        Real.sum_sqrt_mul_sqrt_le _ (fun q ↦ mul_nonneg (hw0 q) (hSA q))
          (fun q ↦ mul_nonneg (hw0 q) (hSB q))
    _ ≤ √((4 * K + 5 * (Q : ℝ) ^ 2 + 4) * ∑ m ∈ range K, ‖a m‖ ^ 2) *
          √((4 * N + 5 * (Q : ℝ) ^ 2 + 4) * ∑ n ∈ range N, ‖b n‖ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hLA) (Real.sqrt_le_sqrt hLB) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        ring

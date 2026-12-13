-- Prove2me | solution 1 for ThreePrimes.sum_conv_mul_weight
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:19:43.235052+00:00
-- url     : https://prove2.me/submissions/01b240af-a04b-4f11-bd47-6d46194c8ff0

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes
theorem solution (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((f * g) n : ℂ) * w n =
      ∑ m ∈ Ioc 0 N, (f m : ℂ) * ∑ k ∈ Ioc 0 (N / m), (g k : ℂ) * w (m * k) := by
  simp only [mul_apply, ofReal_sum, sum_mul]
  trans ∑ n ∈ Ioc 0 N, ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N with x.1 * x.2 = n,
      ((f x.1 * g x.2 : ℝ) : ℂ) * w (x.1 * x.2)
  · refine sum_congr rfl fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn.1.ne' hn.2]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [(mem_filter.1 hx).2]
  · simp_rw [sum_filter]
    rw [sum_comm, sum_product]
    refine sum_congr rfl fun m hm ↦ ?_
    simp only [mem_Ioc] at hm
    rw [mul_sum]
    have : ∀ k ∈ Ioc 0 N, (∑ n ∈ Ioc 0 N, if m * k = n then
        ((f m * g k : ℝ) : ℂ) * w (m * k) else 0) =
        if k ≤ N / m then (f m : ℂ) * ((g k : ℂ) * w (m * k)) else 0 := by
      intro k hk
      simp only [mem_Ioc] at hk
      rw [sum_ite_eq]
      have hiff : m * k ∈ Ioc 0 N ↔ k ≤ N / m := by
        rw [mem_Ioc, Nat.le_div_iff_mul_le hm.1]
        constructor
        · intro h; rw [mul_comm]; exact h.2
        · intro h; exact ⟨Nat.mul_pos hm.1 hk.1, by rw [mul_comm]; exact h⟩
      by_cases h : k ≤ N / m
      · rw [if_pos (hiff.2 h), if_pos h]; push_cast; ring
      · rw [if_neg (fun h' ↦ h (hiff.1 h')), if_neg h]
    rw [sum_congr rfl this, ← sum_filter]
    apply sum_congr _ (fun _ _ ↦ rfl)
    ext k
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.trans (Nat.div_le_self _ _)⟩, h2⟩

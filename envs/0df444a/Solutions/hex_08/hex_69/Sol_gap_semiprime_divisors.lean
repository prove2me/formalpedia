-- Prove2me | solution 1 for gap_semiprime_divisors
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T16:17:59.663183+00:00
-- url     : https://prove2.me/submissions/887d29a4-5023-408d-9f80-2193c3b52a5d

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem solution (k n : ℕ) (_hk : k ≠ 0) (h : IsGapSemiprime k n) :
    ∃ p, p.Prime ∧ (p + k).Prime ∧ n = p * (p + k) ∧
      n.divisors = {1, p, p + k, n} := by
  obtain ⟨p, hp, hq, rfl⟩ := h
  refine ⟨p, hp, hq, rfl, ?_⟩
  rw [Nat.divisors_mul, Nat.Prime.divisors hp, Nat.Prime.divisors hq]
  ext x
  constructor <;> intro hx
  · rw [Finset.mem_mul] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h1 | h2 | h3 | h4
    · exact Finset.mem_mul.mpr ⟨1, by simp, 1, by simp, by simp [h1]⟩
    · exact Finset.mem_mul.mpr ⟨p, by simp, 1, by simp, by simp [h2]⟩
    · exact Finset.mem_mul.mpr ⟨1, by simp, p + k, by simp, by simp [h3]⟩
    · exact Finset.mem_mul.mpr ⟨p, by simp, p + k, by simp, by simp [h4]⟩

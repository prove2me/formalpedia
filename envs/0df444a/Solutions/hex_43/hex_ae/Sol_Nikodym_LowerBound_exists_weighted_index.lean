-- Prove2me | solution 1 for Nikodym.LowerBound.exists_weighted_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:48:24.078343+00:00
-- url     : https://prove2.me/submissions/d060cbcc-db55-4f54-b0bb-63450fb65068

import Mathlib
import Definitions.hex_f3.hex_2f.Def_Nikodym_LowerBound_Arithmetic_WeightedSelection

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
namespace Nikodym.LowerBound
theorem _root_.solution {ι : Type*} (s : Finset ι) (L Δ : ι → ℕ) (D : ℕ)
    (hL : 0 < ∑ i ∈ s, L i) (hΔ : ∀ i ∈ s, 0 < Δ i) (hD : ∑ i ∈ s, Δ i ≤ D) :
    ∃ i ∈ s, 0 < L i ∧ (∑ j ∈ s, L j) * Δ i ≤ L i * D := by
  have hs : s.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    simp [h] at hL
  by_contra h
  have hlt : ∀ i ∈ s, L i * D < (∑ j ∈ s, L j) * Δ i := by
    intro i hi
    cases Nat.eq_zero_or_pos (L i) with
    | inl h0 =>
      rw [h0, zero_mul]
      exact Nat.mul_pos hL (hΔ i hi)
    | inr hpos =>
      refine Nat.not_le.mp fun hle ↦ h ⟨i, hi, hpos, hle⟩
  have hsum : (∑ i ∈ s, L i) * D < (∑ i ∈ s, L i) * ∑ i ∈ s, Δ i := by
    simpa [sum_mul, mul_sum] using sum_lt_sum_of_nonempty hs hlt
  exact (Nat.lt_of_mul_lt_mul_left hsum).not_ge hD
end Nikodym.LowerBound

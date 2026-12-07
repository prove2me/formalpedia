-- Prove2me | solution 1 for CitySieve.exponent_dependency
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T02:32:22.305295+00:00
-- url     : https://prove2.me/submissions/98f53cc6-21ae-436e-a4ea-2ddadae21a20

import Mathlib
import Definitions.hex_b8.hex_62.Def_CitySieve


namespace CitySieve

theorem exponent_dependency' {ι : Type*} [Fintype ι] {m : ℕ} (v : Fin m → ι → ℕ)
    (hm : Fintype.card ι < m) :
    ∃ S : Finset (Fin m), S.Nonempty ∧ ∀ j, Even (∑ i ∈ S, v i j) := by
  classical
  let w : Fin m → ι → ZMod 2 := fun i j => (v i j : ZMod 2)
  have hli : ¬ LinearIndependent (ZMod 2) w := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hli
  obtain ⟨g, hg, i0, hi0⟩ := hli
  refine ⟨Finset.univ.filter fun i => g i ≠ 0, ⟨i0, by simp [hi0]⟩, fun j => ?_⟩
  have hg1 : ∀ i, g i ≠ 0 → g i = 1 := by
    intro i hi
    have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact this _ hi
  have hj := congrFun hg j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
  rw [← ZMod.natCast_eq_zero_iff_even]
  push_cast
  calc _ = ∑ x, g x * w x j := ?_
    _ = 0 := hj
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : g i = 0
  · simp [h]
  · simp [h, hg1 i h, w]

end CitySieve

open CitySieve


theorem solution {ι : Type*} [Fintype ι] {m : ℕ} (v : Fin m → ι → ℕ)
    (hm : Fintype.card ι < m) :
    ∃ S : Finset (Fin m), S.Nonempty ∧ ∀ j, Even (∑ i ∈ S, v i j) := by
  apply CitySieve.exponent_dependency' <;> assumption

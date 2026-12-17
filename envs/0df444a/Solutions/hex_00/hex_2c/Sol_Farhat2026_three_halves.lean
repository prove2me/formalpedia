-- Prove2me | solution 1 for Farhat2026.three_halves
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:23:04.977785+00:00
-- url     : https://prove2.me/submissions/6b402793-7a0a-4f18-a2e6-e1a62d346f30

import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
import Mathlib
namespace Farhat2026

open Finset

theorem _root_.solution :
    let conf := (univ : Finset (Finset (Fin 3))).filter
      (fun C => C.Nonempty ∧ ∑ _i ∈ C, (1 / 2 : ℝ) ≤ 1)
    (∀ x : Finset (Fin 3) → ℝ, (∀ C, 0 ≤ x C) →
        (∀ i, 1 ≤ ∑ C ∈ conf.filter (fun C => i ∈ C), x C) → 3 / 2 ≤ ∑ C ∈ conf, x C) ∧
    (∃ x : Finset (Fin 3) → ℝ, (∀ C, 0 ≤ x C) ∧
        (∀ i, 1 ≤ ∑ C ∈ conf.filter (fun C => i ∈ C), x C) ∧ ∑ C ∈ conf, x C = 3 / 2) ∧
    (univ : Finset (Fin 3)) ∉ conf ∧
    ∃ C₁ ∈ conf, ∃ C₂ ∈ conf, C₁ ∪ C₂ = univ := by
  intro conf
  have hconf : conf = {{0},{1},{2},{0,1},{0,2},{1,2}} := by
    have : conf = univ.filter (fun C : Finset (Fin 3) => C.Nonempty ∧ C.card ≤ 2) := by
      show Finset.filter _ _ = _
      apply Finset.filter_congr
      intro C _
      simp only [Finset.sum_const, nsmul_eq_mul]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have : (C.card : ℝ) ≤ 2 := by linarith
        exact_mod_cast this
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have : (C.card : ℝ) ≤ 2 := by exact_mod_cast h2
        linarith
    rw [this]; decide
  have f0 : conf.filter (fun C => (0 : Fin 3) ∈ C) = {{0},{0,1},{0,2}} := by rw [hconf]; decide
  have f1 : conf.filter (fun C => (1 : Fin 3) ∈ C) = {{1},{0,1},{1,2}} := by rw [hconf]; decide
  have f2 : conf.filter (fun C => (2 : Fin 3) ∈ C) = {{2},{0,2},{1,2}} := by rw [hconf]; decide
  have S : ∀ x : Finset (Fin 3) → ℝ, ∑ C ∈ conf, x C = x {0} + x {1} + x {2} + x {0,1} + x {0,2} + x {1,2} := by
    intro x; rw [hconf]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  have S0 : ∀ x : Finset (Fin 3) → ℝ, ∑ C ∈ conf.filter (fun C => (0 : Fin 3) ∈ C), x C = x {0} + x {0,1} + x {0,2} := by
    intro x; rw [f0, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  have S1 : ∀ x : Finset (Fin 3) → ℝ, ∑ C ∈ conf.filter (fun C => (1 : Fin 3) ∈ C), x C = x {1} + x {0,1} + x {1,2} := by
    intro x; rw [f1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  have S2 : ∀ x : Finset (Fin 3) → ℝ, ∑ C ∈ conf.filter (fun C => (2 : Fin 3) ∈ C), x C = x {2} + x {0,2} + x {1,2} := by
    intro x; rw [f2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  refine ⟨fun x hx h => ?_, ⟨fun C => if C.card = 2 then 1/2 else 0, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2
    rw [S0] at h0; rw [S1] at h1; rw [S2] at h2; rw [S]
    linarith [hx {0}, hx {1}, hx {2}]
  · intro C; dsimp only; split_ifs <;> norm_num
  · intro i
    fin_cases i
    · show 1 ≤ ∑ C ∈ conf.filter (fun C => (0 : Fin 3) ∈ C), (fun C : Finset (Fin 3) => if C.card = 2 then (1/2:ℝ) else 0) C
      rw [S0]; simp; norm_num
    · show 1 ≤ ∑ C ∈ conf.filter (fun C => (1 : Fin 3) ∈ C), (fun C : Finset (Fin 3) => if C.card = 2 then (1/2:ℝ) else 0) C
      rw [S1]; simp; norm_num
    · show 1 ≤ ∑ C ∈ conf.filter (fun C => (2 : Fin 3) ∈ C), (fun C : Finset (Fin 3) => if C.card = 2 then (1/2:ℝ) else 0) C
      rw [S2]; simp; norm_num
  · rw [S]; simp; norm_num
  · rw [hconf]; decide
  · refine ⟨{0,1}, by rw [hconf]; decide, {1,2}, by rw [hconf]; decide, by decide⟩

end Farhat2026


-- Prove2me | solution 1 for MindUpload.MaskedEEG.templateCoefficientFeasible
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T03:15:06.154921+00:00
-- url     : https://prove2.me/submissions/f7a76a0c-9613-4892-aea5-878596384e46

import Mathlib.Data.Real.Basic
namespace MindUpload.MaskedEEG

theorem templateCoefficientFeasible
    (lo hi : Bool → Bool → ℝ) (seen : Bool → Bool → Bool) (a : ℝ) :
    (∃ c b : ℝ, ∀ s t : Bool, seen s t = true →
      lo s t ≤ c + (if s then a else -a) + (if t then b else -b) ∧
      c + (if s then a else -a) + (if t then b else -b) ≤ hi s t) ↔
    (∀ s t : Bool, seen s t = true → lo s t ≤ hi s t) ∧
    (∀ t : Bool, seen true t = true → seen false t = true →
      lo true t - hi false t ≤ 2 * a ∧ 2 * a ≤ hi true t - lo false t) := by
  constructor
  · rintro ⟨c, b, h⟩
    refine ⟨fun s t hst => (h s t hst).1.trans (h s t hst).2, fun t hT hF => ?_⟩
    have A := h true t hT
    have B := h false t hF
    simp only [if_true, Bool.false_eq_true, if_false] at A B
    obtain ⟨A1, A2⟩ := A
    obtain ⟨B1, B2⟩ := B
    constructor <;> grind
  · rintro ⟨h1, h2⟩
    let y : Bool → ℝ := fun t => if seen true t = true then
      (if seen false t = true then max (lo true t - a) (lo false t + a) else lo true t - a)
      else lo false t + a
    have key : ∀ s t, seen s t = true →
        lo s t ≤ y t + (if s then a else -a) ∧ y t + (if s then a else -a) ≤ hi s t := by
      intro s t hst
      have hlh := h1 s t hst
      cases s
      · have hF : seen false t = true := hst
        by_cases hT : seen true t = true
        · have h22 := h2 t hT hF
          have hT' := h1 true t hT
          simp only [y, hT, hF, if_true, Bool.false_eq_true, if_false]
          constructor
          · have := le_max_right (lo true t - a) (lo false t + a)
            grind
          · rcases max_cases (lo true t - a) (lo false t + a) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
              rw [hm] <;> grind
        · simp only [y, hT, hF, if_true, Bool.false_eq_true, if_false]
          constructor <;> grind
      · have hT : seen true t = true := hst
        by_cases hF : seen false t = true
        · have h22 := h2 t hT hF
          have hF' := h1 false t hF
          simp only [y, hT, hF, if_true]
          constructor
          · have := le_max_left (lo true t - a) (lo false t + a)
            grind
          · rcases max_cases (lo true t - a) (lo false t + a) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
              rw [hm] <;> grind
        · simp only [y, hT, hF, if_true, if_false, Bool.false_eq_true]
          constructor <;> grind
    refine ⟨(y true + y false) / 2, (y true - y false) / 2, fun s t hst => ?_⟩
    have e : (y true + y false) / 2 + (if s then a else -a) +
        (if t then (y true - y false) / 2 else -((y true - y false) / 2)) =
        y t + (if s then a else -a) := by
      cases t <;> simp <;> grind
    rw [e]
    exact key s t hst

end MindUpload.MaskedEEG

open MindUpload.MaskedEEG in
theorem solution
    (lo hi : Bool → Bool → ℝ) (seen : Bool → Bool → Bool) (a : ℝ) :
    (∃ c b : ℝ, ∀ s t : Bool, seen s t = true →
      lo s t ≤ c + (if s then a else -a) + (if t then b else -b) ∧
      c + (if s then a else -a) + (if t then b else -b) ≤ hi s t) ↔
    (∀ s t : Bool, seen s t = true → lo s t ≤ hi s t) ∧
    (∀ t : Bool, seen true t = true → seen false t = true →
      lo true t - hi false t ≤ 2 * a ∧ 2 * a ≤ hi true t - lo false t) := 
  MindUpload.MaskedEEG.templateCoefficientFeasible lo hi seen a

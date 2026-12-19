-- Prove2me | solution 1 for ChoresWMMS.degenerate_scale_case
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:32:08.059138+00:00
-- url     : https://prove2.me/submissions/632b9b96-756d-41a0-8108-012f933116a3

import Mathlib

open Finset

theorem solution {H : Type} [Fintype H] (p : H → ℝ) (hp : ∀ h, 0 ≤ p h)
    (s t ρ ωt ωu : ℝ) (hωt0 : 0 ≤ ωt) (hmono : ωt ≤ ωu) (hωu : ωu = 0) :
    ωt = 0 ∧
    (∑ h, max (p h - s * t * ωt) 0) = ∑ h, p h ∧
    (∑ h, max (p h - ρ * (s * t) * ωu) 0) = ∑ h, p h ∧
    (∑ h, max (p h - s * t * ωt) 0) - (∑ h, max (p h - ρ * (s * t) * ωu) 0) +
      s * t * ωt * ((univ.filter (fun h => s * t * ωt < p h)).card : ℝ) = 0 := by
  have h0 : ωt = 0 := le_antisymm (hmono.trans hωu.le) hωt0
  subst h0; subst hωu
  have hE : (∑ h, max (p h - 0) 0) = ∑ h, p h :=
    sum_congr rfl (fun h _ => by rw [sub_zero, max_eq_left (hp h)])
  simp only [mul_zero, zero_mul] at hE ⊢
  exact ⟨trivial, hE, hE, by ring⟩

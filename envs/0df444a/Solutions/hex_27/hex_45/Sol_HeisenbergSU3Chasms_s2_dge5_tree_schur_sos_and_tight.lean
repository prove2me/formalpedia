-- Prove2me | solution 1 for HeisenbergSU3Chasms.s2_dge5_tree_schur_sos_and_tight
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:06:05.802559+00:00
-- url     : https://prove2.me/submissions/78c8b748-8dd8-4165-b963-5d213257ae60

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms
theorem solution (x1 x2 z1 z2 : Rat) :
    let Q := (x1 + x2 + z1 + z2) * (x1 + x2 + z1 + z2) - 2 * (x1*x1 + x2*x2 + z1*z1 + z2*z2)
    let N := x1*x1 + x2*x2 + z1*z1 + z2*z2
    Q - (-2) * N = (x1 + x2 + z1 + z2) * (x1 + x2 + z1 + z2) ∧
    0 ≤ Q - (-2) * N ∧
    ((1 + (-1) + 0 + 0) * (1 + (-1) + 0 + 0) - 2 * 2 = (-2 : Rat) * 2) := by
  have sq : ∀ a : Rat, 0 ≤ a * a := by
    intro a
    rcases (Rat.le_total : (0:Rat) ≤ a ∨ a ≤ 0) with h | h
    · exact Rat.mul_nonneg h h
    · have h' : 0 ≤ -a := by grind
      have := Rat.mul_nonneg h' h'
      grind
  intro Q N
  have e : Q - (-2) * N = (x1 + x2 + z1 + z2) * (x1 + x2 + z1 + z2) := by simp only [Q, N]; grind
  refine ⟨e, ?_, by grind⟩
  rw [e]; exact sq _

-- Prove2me | solution 1 for CommutatorMagic.d6_unitary_orthogonal_kernels_three_real_roots
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:41:14.835633+00:00
-- url     : https://prove2.me/submissions/f69220c3-ded5-4d90-9747-3790cb366efc

import Mathlib.Tactic

theorem solution :
    let qU : Int → Int := fun u => 7 * u * u * u - 540 * u * u + 750 * u - 32
    let qO : Int → Int := fun u => 28 * u * u * u - 1890 * u * u + 2250 * u - 80
    (qU 0 < 0 ∧ qU 1 > 0 ∧ qU 2 < 0 ∧ qU 100 > 0) ∧
    (qO 0 < 0 ∧ qO 1 > 0 ∧ qO 2 < 0 ∧ qO 100 > 0) := by
  intro qU qO; simp only [qU, qO]; norm_num

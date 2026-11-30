-- Prove2me | solution 1 for PvsNP.selected_record_scale_charge
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T20:34:24.363804+00:00
-- url     : https://prove2.me/submissions/3a0e7661-f198-4ec8-ae54-d923dc3184c3

import Mathlib

set_option autoImplicit false

theorem solution {Record : Type*} (records : Finset Record)
    (mass scale codeWeight : Record → ℝ)
    (massNonneg : ∀ r ∈ records, 0 ≤ mass r)
    (scalePos : ∀ r ∈ records, 0 < scale r)
    (weightPos : ∀ r ∈ records, 0 < codeWeight r)
    (fibreBound : ∀ r ∈ records, mass r * scale r ≤ 1) :
    ∑ r ∈ records, mass r * (Real.log (scale r) + Real.log (codeWeight r)) ≤
      ∑ r ∈ records, codeWeight r := by
  apply Finset.sum_le_sum
  intro r hr
  rw [← Real.log_mul (scalePos r hr).ne' (weightPos r hr).ne']
  have logBound : Real.log (scale r * codeWeight r) ≤ scale r * codeWeight r :=
    (Real.log_le_sub_one_of_pos (mul_pos (scalePos r hr) (weightPos r hr))).trans
      (sub_le_self _ zero_le_one)
  calc
    _ ≤ mass r * (scale r * codeWeight r) :=
      mul_le_mul_of_nonneg_left logBound (massNonneg r hr)
    _ = (mass r * scale r) * codeWeight r := (mul_assoc _ _ _).symm
    _ ≤ codeWeight r := by
      simpa using mul_le_mul_of_nonneg_right (fibreBound r hr) (weightPos r hr).le

#print axioms solution

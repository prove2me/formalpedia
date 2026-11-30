-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.psi_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:38:06.822742+00:00
-- url     : https://prove2.me/submissions/1bb7d43a-210c-499e-a82d-6e4dbb798888

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_98.hex_cf.Thm_SumsDifferences_GridClosedForm_Z_nonneg
public import Theorems.hex_76.hex_fb.Thm_SumsDifferences_GridClosedForm_Z_weight
public import Theorems.hex_13.hex_3b.Thm_SumsDifferences_GridClosedForm_tau_nonneg
public import Theorems.hex_37.hex_71.Thm_SumsDifferences_GridClosedForm_tau_two

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
variable {f : ℕ → ℝ} (hf : ∀ k, f (k + 2) + f k ≤ 2 * f (k + 1))
include hf
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (m : ℕ) : Z (m + 1) * tau f (m + 2) ≤ Z (m + 2) * tau f (m + 4) := by
  have hw := Z_weight m
  have ht := tau_two hf m
  have t2 := tau_nonneg hf (m + 2)
  have z2 := Z_nonneg (m + 2)
  have key : (m + 1) * (Z (m + 1) * tau f (m + 2)) ≤ (m + 1) * (Z (m + 2) * tau f (m + 4)) := by
    nlinarith [mul_le_mul_of_nonneg_right hw t2, mul_le_mul_of_nonneg_left ht z2]
  exact le_of_mul_le_mul_left key (by positivity)
end SumsDifferences.GridClosedForm

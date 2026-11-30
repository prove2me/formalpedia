-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.tau_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:37.817712+00:00
-- url     : https://prove2.me/submissions/e9f4bbaf-1130-4808-907b-b4169934693f

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_13.hex_3b.Thm_SumsDifferences_GridClosedForm_tau_nonneg
public import Theorems.hex_25.hex_4e.Thm_SumsDifferences_GridClosedForm_tau_ratio

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
variable {f : ℕ → ℝ} (hf : ∀ k, f (k + 2) + f k ≤ 2 * f (k + 1))
include hf
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (m : ℕ) : (m + 3) * tau f (m + 2) ≤ (m + 1) * tau f (m + 4) := by
  have r1 := tau_ratio hf (m + 1)
  have r2 := tau_ratio hf (m + 2)
  push_cast at r1 r2
  rw [show m + 1 + 1 = m + 2 by ring, show m + 1 + 2 = m + 3 by ring] at r1
  rw [show m + 2 + 1 = m + 3 by ring, show m + 2 + 2 = m + 4 by ring] at r2
  have t2 := tau_nonneg hf (m + 2)
  have t3 := tau_nonneg hf (m + 3)
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  -- (m+1)(m+2) τ(m+4) ≥ (m+1)(m+3) τ(m+3) ≥ (m+3)(m+2) τ(m+2)
  have key : (m + 2) * ((m + 3) * tau f (m + 2)) ≤ (m + 2) * ((m + 1) * tau f (m + 4)) := by
    nlinarith
  exact le_of_mul_le_mul_left key (by positivity)
end SumsDifferences.GridClosedForm

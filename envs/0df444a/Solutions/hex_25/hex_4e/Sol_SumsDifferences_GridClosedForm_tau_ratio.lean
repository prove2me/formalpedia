-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.tau_ratio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:10.003361+00:00
-- url     : https://prove2.me/submissions/2d35ca79-37a4-43e2-b3df-7e2eb43d9b61

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_08.hex_f9.Thm_SumsDifferences_GridClosedForm_tau_succ
public import Theorems.hex_87.hex_16.Thm_SumsDifferences_GridClosedForm_tau_bound

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
variable {f : ℕ → ℝ} (hf : ∀ k, f (k + 2) + f k ≤ 2 * f (k + 1))
include hf
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (m : ℕ) : (m + 1) * tau f (m + 1) ≤ m * tau f (m + 2) := by
  have e : tau f (m + 2) = tau f (m + 1) + ((f 1 - f 0) - (f (m + 2) - f (m + 1))) :=
    tau_succ f (m + 1)
  have := tau_bound hf m
  rw [e]
  nlinarith
end SumsDifferences.GridClosedForm

-- Prove2me | Definitions.hex_e9.hex_d8.Def_B66P0204
-- name    : B66P0204
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:40:00.737134+00:00
-- url     : https://prove2.me/theorems/e9d8743a-843f-575f-b414-7287a81cd25a
-- title:
--   Mark counts for finite sampling laws
-- statement:
--   The sequential count law, its constant-probability and without-replacement kernels, and total variation on the finite count support.
-- source:
--   Formalized research result, inventory entry P02-04.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

open scoped BigOperators

namespace MarkedSampling

noncomputable def clipUnit (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Count masses after sequential binary draws. `step i j` is the chance of a
mark after `i` draws containing `j` marks. -/
noncomputable def countLaw (step : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j=0 then 1 else 0
  | i+1, j => (1-step i j)*countLaw step i j +
      if j=0 then 0 else step i (j-1)*countLaw step i (j-1)

/-- Drawing a new uniformly random item from the remaining population. The
clip has no effect at reachable counts and defines values at unreachable ones. -/
noncomputable def without (N K : ℕ) : ℕ → ℕ → ℝ :=
  countLaw (fun i j => clipUnit (((K:ℝ)-j)/((N:ℝ)-i)))

/-- Drawing independently with replacement. -/
noncomputable def iid (N K : ℕ) : ℕ → ℕ → ℝ :=
  countLaw (fun _ _ => (K:ℝ)/N)

noncomputable def countTV (r : ℕ) (μ ν : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range (r+1), |μ j-ν j|)/2

end MarkedSampling



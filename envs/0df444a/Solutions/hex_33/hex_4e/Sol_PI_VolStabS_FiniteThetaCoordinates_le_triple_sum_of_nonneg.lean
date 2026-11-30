-- Prove2me | solution 1 for PI.VolStabS.FiniteThetaCoordinates.le_triple_sum_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T09:09:43.176194+00:00
-- url     : https://prove2.me/submissions/c0ff5981-373c-47b9-acc4-4538a634d842

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

open scoped BigOperators

set_option autoImplicit false

theorem solution {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (f : ι → κ → ν → ℝ) (hf : ∀ i j k, 0 ≤ f i j k) (i : ι) (j : κ) (k : ν) :
    f i j k ≤ ∑ i, ∑ j, ∑ k, f i j k := by
  classical
  calc
    f i j k ≤ ∑ k, f i j k := by
      simpa using
        (Finset.single_le_sum (fun x _ => hf i j x) (a := k) (h := Finset.mem_univ k))
    _ ≤ ∑ j, ∑ k, f i j k := by
      simpa using
        (Finset.single_le_sum
          (fun x _ => Finset.sum_nonneg (fun y _ => hf i x y))
          (a := j) (h := Finset.mem_univ j))
    _ ≤ ∑ i, ∑ j, ∑ k, f i j k := by
      simpa using
        (Finset.single_le_sum
          (fun x _ => Finset.sum_nonneg (fun y _ =>
            Finset.sum_nonneg (fun z _ => hf x y z)))
          (a := i) (h := Finset.mem_univ i))

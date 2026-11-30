-- Prove2me | solution 1 for PvsNP.isolated_signature_candidate_of_patch
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T21:25:26.227065+00:00
-- url     : https://prove2.me/submissions/63b8039c-2b85-47c5-9762-31cc56227e9d

import Mathlib

set_option autoImplicit false

theorem solution {Row Col Bit Code : Type*}
    [Fintype Row] [Fintype Col] [DecidableEq Bit] [DecidableEq Code]
    (signature : Row → (Col → Bit) → Code)
    (reference patched candidate : Row → Col → Bit) (edits tolerance : ℕ)
    (rawDistance : (∑ r : Row, hammingDist (reference r) (patched r)) ≤ edits)
    (withinTolerance : hammingDist (fun r => signature r (patched r))
      (fun r => signature r (candidate r)) ≤ tolerance)
    (isolated : candidate ≠ reference → edits + tolerance <
      hammingDist (fun r => signature r (reference r)) (fun r => signature r (candidate r))) :
    candidate = reference := by
  classical
  let sig (x : Row → Col → Bit) (r : Row) := signature r (x r)
  have first : hammingDist (sig reference) (sig patched) ≤ edits := by
    calc
      _ = ∑ r : Row, if sig reference r ≠ sig patched r then 1 else 0 := by
        rw [hammingDist, ← Finset.sum_filter]
        simp
      _ ≤ ∑ r : Row, hammingDist (reference r) (patched r) := by
        apply Finset.sum_le_sum
        intro r _
        split_ifs with different
        · apply Nat.one_le_iff_ne_zero.mpr
          intro noDifference
          exact different (congrArg (signature r) (hammingDist_eq_zero.mp noDifference))
        · exact Nat.zero_le _
      _ ≤ edits := rawDistance
  by_contra! foreign
  have distance := hammingDist_triangle (sig reference) (sig patched) (sig candidate)
  exact (not_le_of_gt (isolated foreign))
    (distance.trans (Nat.add_le_add first withinTolerance))

#print axioms solution

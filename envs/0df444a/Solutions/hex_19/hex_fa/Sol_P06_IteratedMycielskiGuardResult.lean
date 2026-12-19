-- Prove2me | solution 1 for P06_IteratedMycielskiGuardResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T23:46:05.766195+00:00
-- url     : https://prove2.me/submissions/dc83ded0-5eb9-4764-8f56-958f1e77e9dc

import Definitions.hex_c2.hex_32.Def_P06_IteratedMycielskiGuardModel
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace P06IteratedMycielskiGuard

local instance : CharP P 2 :=
  charP_of_injective_algebraMap
    (R := ZMod 2) (A := P) (MvPolynomial.C_injective Nat (ZMod 2)) 2

theorem local_apex_partition (q : Nat) (w : Nat → P) :
    apexCoverage q w + guardSum q w = 1 := by
  have htwo : (2 : P) = 0 := CharP.cast_eq_zero P 2
  induction q with
  | zero => simp [apexCoverage, guardSum]
  | succ q ih =>
      have hguard : guardSum (q + 1) w = guardSum q w + apexGuard w q := by
        unfold guardSum
        rw [Finset.sum_range_succ]
      rw [hguard]
      change (∏ a ∈ Finset.range (q + 1), (1 + w a)) +
          (guardSum q w + apexGuard w q) = 1
      rw [Finset.prod_range_succ]
      change apexCoverage q w * (1 + w q) +
          (guardSum q w + apexGuard w q) = 1
      have hprefix : guardPrefix w q = apexCoverage q w := by
        simp [guardPrefix, apexCoverage]
      rw [apexGuard, hprefix]
      change apexCoverage q w * (1 + w q) +
          (guardSum q w + w q * apexCoverage q w) = 1
      calc
        apexCoverage q w * (1 + w q) +
            (guardSum q w + w q * apexCoverage q w) =
            (apexCoverage q w + guardSum q w) +
              apexCoverage q w * w q + w q * apexCoverage q w := by ring
        _ = 1 + apexCoverage q w * w q + w q * apexCoverage q w := by rw [ih]
        _ = 1 := by
          ring_nf
          rw [htwo]
          simp

private theorem range_prefix_succ (t : Nat) (w : Nat → Nat → P) :
    (∏ s ∈ Finset.range (t + 1), apexCoverage (colorCount s + 1) (w s)) =
      iteratedCoverage t w * apexCoverage (colorCount t + 1) (w t) := by
  simp [iteratedCoverage, Finset.prod_range_succ]

private theorem range_firstApex_succ (t : Nat) (w : Nat → Nat → P) :
    iteratedFirstApex (t + 1) w = iteratedFirstApex t w +
      iteratedCoverage t w * guardSum (colorCount t + 1) (w t) := by
  unfold iteratedFirstApex
  rw [Finset.sum_range_succ]
  simp [iteratedCoverage]

theorem iterated_apex_partition (t : Nat) (w : Nat → Nat → P) :
    iteratedCoverage t w + iteratedFirstApex t w = 1 := by
  induction t with
  | zero => simp [iteratedCoverage, iteratedFirstApex]
  | succ t ih =>
      change (∏ s ∈ Finset.range (t + 1),
          apexCoverage (colorCount s + 1) (w s)) +
        (∑ s ∈ Finset.range (t + 1),
          (∏ r ∈ Finset.range s, apexCoverage (colorCount r + 1) (w r)) *
            guardSum (colorCount s + 1) (w s)) = 1
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      change iteratedCoverage t w *
          apexCoverage (colorCount t + 1) (w t) +
        (iteratedFirstApex t w + iteratedCoverage t w *
          guardSum (colorCount t + 1) (w t)) = 1
      calc
        iteratedCoverage t w * apexCoverage (colorCount t + 1) (w t) +
            (iteratedFirstApex t w + iteratedCoverage t w *
              guardSum (colorCount t + 1) (w t)) =
            iteratedCoverage t w *
              (apexCoverage (colorCount t + 1) (w t) +
                guardSum (colorCount t + 1) (w t)) +
              iteratedFirstApex t w := by ring
        _ = iteratedCoverage t w + iteratedFirstApex t w := by
          rw [local_apex_partition]
          ring
        _ = 1 := ih

/-- Repeated first-true apex resolution: after `t` rounds, the all-coverage
branch plus the disjoint first-apex branches is the constant-one polynomial. -/
theorem solution (t : Nat) (w : Nat → Nat → P) :
    iteratedCoverage t w + iteratedFirstApex t w = 1 :=
  iterated_apex_partition t w

#print axioms solution
end P06IteratedMycielskiGuard

/-- Root-level platform theorem entry point. -/
theorem solution (t : Nat) (w : Nat → Nat → P06IteratedMycielskiGuard.P) :
    P06IteratedMycielskiGuard.iteratedCoverage t w +
      P06IteratedMycielskiGuard.iteratedFirstApex t w = 1 :=
  P06IteratedMycielskiGuard.solution t w

#print axioms _root_.solution
end

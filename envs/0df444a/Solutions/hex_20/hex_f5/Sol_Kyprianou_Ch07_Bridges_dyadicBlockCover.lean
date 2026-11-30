-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.dyadicBlockCover
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:31:23.127491+00:00
-- url     : https://prove2.me/submissions/0837d59e-fdaa-4323-b032-cdb688341fdb

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution (k n : Nat) (hk : 0 < k) (hn : k ≤ n) :
    ∃ j : Nat, 2^j*k ≤ n ∧ n < 2^(j+1)*k := by
  have hpow (l : Nat) : l+1 ≤ 2^l := by
    induction l with
    | zero => decide
    | succ l ih => rw [pow_succ]; omega
  have hl : n < 2^n := by have := hpow n; omega
  have hEx : ∃ j : Nat, n < 2^j*k := by
    refine ⟨n, hl.trans_le ?_⟩
    simpa using Nat.mul_le_mul_left (2^n) (show 1 ≤ k by omega)
  let j := Nat.find hEx
  have hJ : n < 2^j*k := Nat.find_spec hEx
  have hj : j ≠ 0 := by
    intro h
    rw [h, pow_zero, one_mul] at hJ
    omega
  refine ⟨j-1, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min hEx (show j-1 < j by omega))
  · rw [show j-1+1=j by omega]
    exact hJ

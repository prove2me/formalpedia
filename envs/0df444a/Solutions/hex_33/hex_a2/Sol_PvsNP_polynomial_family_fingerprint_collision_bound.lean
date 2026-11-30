-- Prove2me | solution 1 for PvsNP.polynomial_family_fingerprint_collision_bound
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T06:31:10.347046+00:00
-- url     : https://prove2.me/submissions/ab938f79-79f0-450b-9e36-f2305ec1d37b

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false

theorem solution {K Candidate : Type}
    [CommRing K] [IsDomain K] [DecidableEq K] [DecidableEq Candidate]
    (seeds : Finset K) (candidates : Finset Candidate)
    (target : Polynomial K) (family : Candidate → Polynomial K)
    (different : ∀ candidate ∈ candidates, target ≠ family candidate) :
    (seeds.filter fun seed => ∃ candidate ∈ candidates,
      target.eval seed = (family candidate).eval seed).card ≤
      ∑ candidate ∈ candidates, (target - family candidate).natDegree := by
  classical
  let rootsFor (candidate : Candidate) := (target - family candidate).roots.toFinset
  have contained : (seeds.filter fun seed => ∃ candidate ∈ candidates,
      target.eval seed = (family candidate).eval seed) ⊆ candidates.biUnion rootsFor := by
    intro seed collision
    obtain ⟨_, candidate, present, equalValue⟩ := Finset.mem_filter.mp collision
    apply Finset.mem_biUnion.mpr
    refine ⟨candidate, present, ?_⟩
    have nonzero := sub_ne_zero.mpr (different candidate present)
    simpa only [rootsFor, Multiset.mem_toFinset, Polynomial.mem_roots nonzero,
      Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero] using equalValue
  calc
    _ ≤ (candidates.biUnion rootsFor).card := Finset.card_le_card contained
    _ ≤ ∑ candidate ∈ candidates, (rootsFor candidate).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun candidate _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (target - family candidate))

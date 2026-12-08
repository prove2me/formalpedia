-- Prove2me | solution 1 for Noba2018.Periodic.orderedClockGapPartition
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:11:47.18346+00:00
-- url     : https://prove2.me/submissions/91a8a682-2020-4c51-a0e6-5c2fa5bdba88

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Nat.Find

open Filter Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (T : ℕ → ℝ) (h0 : 0 ≤ T 0) (hT : StrictMono T)
    (htop : Tendsto T atTop atTop) (w : ℕ → ℝ≥0∞) (t : ℝ) :
    (∑' n : ℕ, if (match n with | 0 => 0 | k+1 => T k) ≤ t ∧ t < T n
      then w n else 0) =
      if 0 ≤ t then w (Nat.card {n : ℕ // T n ≤ t}) else 0 := by
  let B : ℕ → ℝ := fun n => match n with | 0 => 0 | k+1 => T k
  change (∑' n : ℕ, if B n ≤ t ∧ t < T n then w n else 0) = _
  by_cases ht : 0 ≤ t
  · rw [if_pos ht]
    have hex : ∃ n, t < T n := (htop.eventually (eventually_gt_atTop t)).exists
    let k := Nat.find hex
    have hTk : t < T k := Nat.find_spec hex
    have hh (n : ℕ) : n < k ↔ T n ≤ t := by
      constructor
      · intro hn
        exact le_of_not_gt (Nat.find_min hex hn)
      · intro hn
        by_contra! hkn
        exact (not_le_of_gt hTk) ((hT.monotone hkn).trans hn)
    let e : {n : ℕ // T n ≤ t} ≃ Fin k := {
      toFun := fun n => ⟨n,(hh n).2 n.property⟩
      invFun := fun n => ⟨n,(hh n).1 n.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    have hc : Nat.card {n : ℕ // T n ≤ t} = k := by
      exact Nat.card_eq_of_equiv_fin e
    rw [hc]
    have hBk : B k ≤ t := by
      cases hkk : k with
      | zero => simpa [hkk,B] using ht
      | succ j =>
        exact (hh j).1 (by rw [hkk]; exact Nat.lt_succ_self j)
    rw [tsum_eq_single k]
    · exact if_pos ⟨hBk,hTk⟩
    · intro n hn
      refine if_neg fun hn' => ?_
      have hkn : k ≤ n := Nat.find_min' hex hn'.2
      have hklt : k < n := lt_of_le_of_ne hkn (Ne.symm hn)
      cases n with
      | zero => exact (Nat.not_lt_zero _) hklt
      | succ j =>
        have hj : k ≤ j := Nat.lt_succ_iff.mp hklt
        exact (not_le_of_gt hTk) ((hT.monotone hj).trans hn'.1)
  · rw [if_neg ht]
    have hBn (n : ℕ) : 0 ≤ B n := by
      cases n with
      | zero => exact le_rfl
      | succ j => exact h0.trans (hT.monotone (Nat.zero_le j))
    have hzero (n : ℕ) : (if B n ≤ t ∧ t < T n then w n else 0) = 0 :=
      if_neg fun hx => ht ((hBn n).trans hx.1)
    simp only [hzero,tsum_zero]

#print axioms solution

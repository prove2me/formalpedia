-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.completedEpochNearMaximumThresholdsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:39:02.676718+00:00
-- url     : https://prove2.me/submissions/35fc13ef-9dd7-460e-99d2-613d9fc952cb

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic
open Set
open scoped NNReal
set_option autoImplicit false

/-- The last completed maximum epoch is the decreasing limit of the last
near-maximal epochs, even when the supremum occurs only at a left limit. -/
theorem solution (X : NNReal → Real) (e : NNReal) (high : Real)
    (hne : ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e ∧ high - eps < X u) :
    let S := {r : NNReal | r ≤ e ∧ ∀ eps : Real, 0 < eps → ∃ u : NNReal,
      u ≤ e ∧ |(u : Real) - (r : Real)| < eps ∧ high - eps < X u}
    let A := fun n : Nat => {v : Real | ∃ u : NNReal, (u : Real) = v ∧
      u ≤ e ∧ high - 1 / ((n : Real) + 1) < X u}
    ((sSup S : NNReal) : Real) = ⨅ n : Nat, sSup (A n) := by
  dsimp only
  let S := {r : NNReal | r ≤ e ∧ ∀ eps : Real, 0 < eps → ∃ u : NNReal,
      u ≤ e ∧ |(u : Real) - (r : Real)| < eps ∧ high - eps < X u}
  let A := fun n : Nat => {v : Real | ∃ u : NNReal, (u : Real) = v ∧
      u ≤ e ∧ high - 1 / ((n : Real) + 1) < X u}
  let b := fun n : Nat => sSup (A n)
  let r := sInf (range b)
  have ha (n : Nat) : (A n).Nonempty := by
    obtain ⟨u, hu, hx⟩ := hne (1 / ((n : Real) + 1)) (by positivity)
    exact ⟨u, u, rfl, hu, hx⟩
  have hab (n : Nat) : BddAbove (A n) := by
    refine ⟨(e : Real), ?_⟩
    rintro v ⟨u, rfl, hu, _⟩
    exact_mod_cast hu
  have hbn (n : Nat) : 0 ≤ b n := by
    obtain ⟨v, u, rfl, hu, hx⟩ := ha n
    exact (NNReal.coe_nonneg u).trans (le_csSup (hab n) ⟨u, rfl, hu, hx⟩)
  have hbe (n : Nat) : b n ≤ (e : Real) := by
    apply csSup_le (ha n)
    rintro v ⟨u, rfl, hu, _⟩
    exact_mod_cast hu
  have hB : BddBelow (range b) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hbn n⟩
  have hrn : 0 ≤ r := le_csInf (range_nonempty b) (by rintro _ ⟨n, rfl⟩; exact hbn n)
  have hrb (n : Nat) : r ≤ b n := csInf_le hB ⟨n, rfl⟩
  have hre : r ≤ (e : Real) := (hrb 0).trans (hbe 0)
  have hanti : Antitone b := by
    intro i j hij
    apply csSup_le (ha j)
    rintro v ⟨u, huv, hu, hx⟩
    apply le_csSup (hab i)
    refine ⟨u, huv, hu, ?_⟩
    have hden : (i : Real) + 1 ≤ (j : Real) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    have htol := one_div_le_one_div_of_le (show 0 < (i : Real) + 1 by positivity) hden
    linarith
  have hrS : r.toNNReal ∈ S := by
    refine ⟨?_, ?_⟩
    · exact_mod_cast (show (r.toNNReal : Real) ≤ (e : Real) by
        rwa [Real.coe_toNNReal _ hrn])
    · intro eps heps
      obtain ⟨v, ⟨n, rfl⟩, hn⟩ := exists_lt_of_csInf_lt (range_nonempty b)
        (show r < r + eps / 2 by linarith)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < eps / 2 by linarith)
      let m := max n k
      have hm1 : b m < r + eps / 2 := (hanti (le_max_left n k)).trans_lt hn
      have hm2 : 1 / ((m : Real) + 1) < eps := by
        have hd : (k : Real) + 1 ≤ (m : Real) + 1 := by
          exact_mod_cast Nat.add_le_add_right (le_max_right n k) 1
        have hh := one_div_le_one_div_of_le (show 0 < (k : Real) + 1 by positivity) hd
        linarith
      obtain ⟨v, ⟨u, rfl, hu, hx⟩, huv⟩ := exists_lt_of_lt_csSup (ha m)
        (show r - eps / 2 < b m by linarith [hrb m])
      have hub := le_csSup (hab m) (show (u : Real) ∈ A m from ⟨u, rfl, hu, hx⟩)
      refine ⟨u, hu, ?_, by linarith⟩
      rw [Real.coe_toNNReal _ hrn, abs_lt]
      constructor <;> linarith
  have hbound : BddAbove S := ⟨e, fun _ h => h.1⟩
  have hupper (q : NNReal) (hq : q ∈ S) : (q : Real) ≤ r := by
    apply le_csInf (range_nonempty b)
    rintro _ ⟨n, rfl⟩
    by_contra! hbad
    let eps := min (1 / ((n : Real) + 1)) (((q : Real) - b n) / 2)
    have heps : 0 < eps := lt_min (by positivity) (by linarith)
    obtain ⟨u, hu, hd, hx⟩ := hq.2 eps heps
    have hx' : high - 1 / ((n : Real) + 1) < X u := by
      have h := min_le_left (1 / ((n : Real) + 1)) (((q : Real) - b n) / 2)
      change eps ≤ 1 / ((n : Real) + 1) at h
      linarith
    have hub := le_csSup (hab n) (show (u : Real) ∈ A n from ⟨u, rfl, hu, hx'⟩)
    have he := min_le_right (1 / ((n : Real) + 1)) (((q : Real) - b n) / 2)
    change eps ≤ ((q : Real) - b n) / 2 at he
    rw [abs_lt] at hd
    linarith
  have hEq : sSup S = r.toNNReal := by
    apply le_antisymm
    · apply csSup_le ⟨r.toNNReal, hrS⟩
      intro q hq
      exact_mod_cast (show (q : Real) ≤ (r.toNNReal : Real) by
        rw [Real.coe_toNNReal _ hrn]; exact hupper q hq)
    · exact le_csSup hbound hrS
  change ((sSup S : NNReal) : Real) = r
  rw [hEq, Real.coe_toNNReal _ hrn]

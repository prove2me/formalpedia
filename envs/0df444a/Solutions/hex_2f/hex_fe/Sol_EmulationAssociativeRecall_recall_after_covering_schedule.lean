-- Prove2me | solution 1 for EmulationAssociativeRecall.recall_after_covering_schedule
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:39:30.863343+00:00
-- url     : https://prove2.me/submissions/434aacfe-82d0-494f-a28d-0084489b36e7

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

/-- Flipping the sign of the weights on `bad` gives the total weight minus twice the
weight on `bad`. -/
theorem coveringSchedule_signedSum_eq {n : Nat} (bad : Finset (Fin n)) (w : Fin n → ℝ) :
    (∑ j, if j ∈ bad then -(w j) else w j) = (∑ j, w j) - 2 * ∑ j ∈ bad, w j := by
  have h : ∀ j, (if j ∈ bad then -(w j) else w j) =
      (w j - (if j ∈ bad then w j else 0)) - (if j ∈ bad then w j else 0) := by
    intro j
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_mem_eq]
  ring

/-- Termwise lower bound: if every `actual j` is within `error j` of `weight j`, the signed
local field is at least `∑ weight - 2 ∑_{bad} weight - ∑ error`. -/
theorem coveringSchedule_signedSum_lower {n : Nat} (bad : Finset (Fin n))
    (w e a : Fin n → ℝ) (ha : ∀ j, |a j - w j| ≤ e j) :
    (∑ j, w j) - 2 * (∑ j ∈ bad, w j) - (∑ j, e j) ≤
      ∑ j, if j ∈ bad then -(a j) else a j := by
  rw [← coveringSchedule_signedSum_eq bad w, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hj := abs_le.mp (ha j)
  split_ifs <;> linarith [hj.1, hj.2]

/-- Under the robust margin, every unit sees a positive local field whenever at most `r`
units are corrupted. -/
theorem coveringSchedule_field_pos (n r : Nat) (bias : Fin n → ℝ)
    (weight error actual : Fin n → Fin n → ℝ)
    (hactual : ∀ i j, |actual i j - weight i j| ≤ error i j)
    (hmargin : ∀ (i : Fin n) (bad : Finset (Fin n)), bad.card ≤ r →
      2 * (∑ j ∈ bad, weight i j) + (∑ j, error i j) < bias i + ∑ j, weight i j)
    (i : Fin n) (bad : Finset (Fin n)) (hbad : bad.card ≤ r) :
    0 < bias i + ∑ j, if j ∈ bad then -(actual i j) else actual i j := by
  have h1 := coveringSchedule_signedSum_lower bad (weight i) (error i) (actual i) (hactual i)
  have h2 := hmargin i bad hbad
  linarith

/-- If a step function erases the visited unit whenever at most `r` units are corrupted,
then folding it over a list keeps at most `r` corrupted units and removes every visited unit. -/
theorem coveringSchedule_foldl_erase {n r : Nat}
    (f : Finset (Fin n) → Fin n → Finset (Fin n))
    (hf : ∀ (S : Finset (Fin n)) (a : Fin n), S.card ≤ r → f S a = S.erase a) :
    ∀ (l : List (Fin n)) (S : Finset (Fin n)), S.card ≤ r →
      (l.foldl f S).card ≤ r ∧ ∀ x ∈ l.foldl f S, x ∈ S ∧ x ∉ l := by
  intro l
  induction l with
  | nil =>
    intro S hS
    exact ⟨hS, fun x hx => ⟨hx, by simp⟩⟩
  | cons a l ih =>
    intro S hS
    rw [List.foldl_cons, hf S a hS]
    obtain ⟨h1, h2⟩ := ih (S.erase a) (le_trans (Finset.card_erase_le) hS)
    refine ⟨h1, fun x hx => ?_⟩
    obtain ⟨hxS, hxl⟩ := h2 x hx
    rw [Finset.mem_erase] at hxS
    exact ⟨hxS.2, by simp [hxS.1, hxl]⟩

theorem solution (n r : Nat) (bias : Fin n → ℝ)
    (weight error actual : Fin n → Fin n → ℝ)
    (hactual : ∀ i j, |actual i j - weight i j| ≤ error i j)
    (hmargin : ∀ (i : Fin n) (bad : Finset (Fin n)), bad.card ≤ r →
      2 * (∑ j ∈ bad, weight i j) + (∑ j, error i j) < bias i + ∑ j, weight i j)
    (start : Finset (Fin n)) (hstart : start.card ≤ r)
    (schedule : List (Fin n)) (hcover : ∀ i : Fin n, i ∈ schedule) :
    schedule.foldl (fun (bad : Finset (Fin n)) (i : Fin n) =>
      if 0 < bias i + (∑ j, if j ∈ bad then -(actual i j) else actual i j)
      then bad.erase i else insert i bad) start = ∅ := by
  obtain ⟨_, hmem⟩ := coveringSchedule_foldl_erase (r := r)
    (fun (bad : Finset (Fin n)) (i : Fin n) =>
      if 0 < bias i + (∑ j, if j ∈ bad then -(actual i j) else actual i j)
      then bad.erase i else insert i bad)
    (fun S a hS => if_pos
      (coveringSchedule_field_pos n r bias weight error actual hactual hmargin a S hS))
    schedule start hstart
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  exact (hmem x hx).2 (hcover x)

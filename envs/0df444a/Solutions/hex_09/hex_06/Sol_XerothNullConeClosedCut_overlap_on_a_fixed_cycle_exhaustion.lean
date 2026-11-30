-- Prove2me | solution 1 for XerothNullConeClosedCut.overlap_on_a_fixed_cycle_exhaustion
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T01:18:11.707561+00:00
-- url     : https://prove2.me/submissions/bf855b88-8196-46dc-ab23-ce848956e312

import Mathlib

open Finset Filter Topology

/-- A complete cycle indexed by j contains the upper label j and r lower
    labels rj,...,rj+r−1. A selected upper label is paired with its lower mate
    precisely when its parent j/r is also a selected cycle. -/
theorem solution (r : ℕ) (hr : 2 ≤ r) :
    ∃ F : ℕ → Finset ℕ, Monotone F ∧ (∀ j, ∃ n, j ∈ F n) ∧
      (∀ n, 0 < (F n).card) ∧
      (∀ n, ((F n).filter (fun j => j / r ∈ F n)).card * (1 + r * (n+1)) = (F n).card) ∧
      Tendsto (fun n => (((F n).filter (fun j => j / r ∈ F n)).card : ℝ) / (F n).card) atTop (𝓝 0) ∧
      (∀ n, ((range n).filter (fun j => j / r ∈ range n)) = range n) := by
  classical
  let b : ℕ → ℕ := Nat.rec 1 (fun n x => 2*r*(n+1)*x)
  let a := fun n => r*(n+1)*b n
  let F := fun n => range (b n) ∪ Ico (a n) (2*a n)
  have bs (n : ℕ) : b (n+1) = 2 * a n := by dsimp [b,a]; ring
  have pos (n : ℕ) : 0 < b n := by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih => rw [bs]; dsimp [a]; positivity
  have ble (n : ℕ) : b n ≤ a n := by
    change b n ≤ r*(n+1)*b n
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have nb (n : ℕ) : n < b n := by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih => rw [bs]; have h:=ble n; have hp:=pos n; omega
  have count (n : ℕ) : (F n).card = b n + a n := by
    have hd : Disjoint (range (b n)) (Ico (a n) (2*a n)) := by
      apply Finset.disjoint_left.mpr; intro x hx1 hx2
      exact (not_le.mpr (mem_range.mp hx1)) ((ble n).trans (mem_Ico.mp hx2).1)
    change (range _ ∪ Ico _ _).card = _
    rw [card_union_of_disjoint hd, card_range, Nat.card_Ico]; omega
  have filtered (n : ℕ) : (F n).filter (fun j => j/r ∈ F n) = range (b n) := by
    ext j
    simp only [mem_filter, F, mem_union, mem_range, mem_Ico]
    constructor
    · rintro ⟨h1,h2⟩
      rcases h1 with h | ⟨lo,hi⟩
      · exact h
      · have rp : 0 < r := by omega
        have small : b n ≤ j / r := by
          apply (Nat.le_div_iff_mul_le rp).mpr
          calc b n * r ≤ (n+1) * (b n*r) := Nat.le_mul_of_pos_left _ (by omega)
            _ = a n := by dsimp [a]; ring
            _ ≤ j := lo
        have big : j / r < a n := (Nat.div_lt_iff_lt_mul rp).mpr
          (hi.trans_le (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (a n) hr))
        omega
    · intro hj; exact ⟨Or.inl hj, Or.inl ((Nat.div_le_self _ _).trans_lt hj)⟩
  refine ⟨F, monotone_nat_of_le_succ (fun n j hj => ?_), ?_, ?_, ?_, ?_, ?_⟩
  · apply mem_union.mpr; left; rw [mem_range,bs]
    rcases mem_union.mp hj with h|h
    · have h0:=ble n; have h1:=mem_range.mp h; omega
    · exact (mem_Ico.mp h).2
  · intro j; exact ⟨j, mem_union.mpr (Or.inl (mem_range.mpr (nb j)))⟩
  · intro n; rw [count]; exact Nat.add_pos_left (pos n) _
  · intro n; rw [filtered, card_range, count]; dsimp [a]; ring
  · have heq (n : ℕ) : (((F n).filter (fun j => j/r ∈ F n)).card : ℝ) / (F n).card =
        1 / (1 + (r : ℝ) * ((n : ℝ)+1)) := by
      rw [filtered,card_range,count]; dsimp [a]; push_cast
      have hp : (0 : ℝ) < Nat.cast (b n) := Nat.cast_pos.mpr (pos n)
      have hrp : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      field_simp <;> ring
    simp_rw [heq]
    have hu : Tendsto (fun n : ℕ => 1+r*(n+1)) atTop atTop :=
      tendsto_atTop_mono (fun n => show n ≤ 1+r*(n+1) by
        have h : n+1 ≤ r*(n+1) := Nat.le_mul_of_pos_left _ (by omega)
        omega) tendsto_id
    have ht : Tendsto (fun m : ℕ => (1:ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    convert ht.comp hu using 1
    funext n
    simp [Function.comp_def]
  · intro n; apply filter_eq_self.mpr; intro j hj
    exact mem_range.mpr ((Nat.div_le_self _ _).trans_lt (mem_range.mp hj))

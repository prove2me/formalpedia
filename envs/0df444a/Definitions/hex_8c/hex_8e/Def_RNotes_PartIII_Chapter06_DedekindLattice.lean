-- Prove2me | Definitions.hex_8c.hex_8e.Def_RNotes_PartIII_Chapter06_DedekindLattice
-- name    : RNotes_PartIII_Chapter06_DedekindLattice
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:02:52.679571+00:00
-- url     : https://prove2.me/theorems/8c8ee8bd-2446-5177-bf82-a99f1f40eef2
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.DedekindLattice
-- statement:
--   Support module `RNotes.PartIII.Chapter06.DedekindLattice` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.DedekindLattice of the rnote repository at 70aab5fc.

import Definitions.hex_04.hex_1b.Def_RNotes_PartIII_Chapter06_DedekindFloorMoments

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.DedekindResidues
open scoped BigOperators

theorem sum_le_cut (f : ℕ → ℝ) {n t : ℕ} (ht : t < n) :
    (∑ r ∈ Finset.range n, if r ≤ t then f r else 0) = ∑ r ∈ Finset.range (t + 1), f r := by
  rw [← Finset.sum_filter]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_gt_cut (f : ℕ → ℝ) {n t : ℕ} (ht : t < n) :
    (∑ r ∈ Finset.range n, if t < r then f r else 0) =
      (∑ r ∈ Finset.range n, f r) - ∑ r ∈ Finset.range (t + 1), f r := by
  rw [← sum_le_cut f ht, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases he : r ≤ t
  · simp [he, Nat.not_lt.mpr he]
  · simp [he, Nat.lt_of_not_ge he]

/-- No interior lattice point lies on a coprime h/k line. -/
theorem lattice_ne {h k r s : ℕ} (hk : 0 < k) (hh : h.Coprime k)
    (hr : r < k) (hs : 0 < s) : h * r ≠ k * s := by
  intro he
  have hd : k ∣ h * r := ⟨s, he⟩
  have hr0 := Nat.eq_zero_of_dvd_of_lt (hh.symm.dvd_of_dvd_mul_left hd) hr
  rw [hr0, mul_zero] at he
  exact (Nat.mul_pos hk hs).ne' he.symm

theorem lattice_cut_complement {h k r s : ℕ} (hh0 : 0 < h) (hk : 0 < k)
    (hh : h.Coprime k) (hr : r < k) (hs : 0 < s) :
    s ≤ h * r / k ↔ k * s / h < r := by
  rw [Nat.le_div_iff_mul_le hk, Nat.div_lt_iff_lt_mul hh0]
  have hn := lattice_ne hk hh hr hs
  constructor
  · intro he
    have : k * s < h * r := lt_of_le_of_ne (by simpa [Nat.mul_comm] using he) hn.symm
    simpa [Nat.mul_comm] using this
  · intro he
    simpa [Nat.mul_comm] using he.le

theorem floor_lt {h k r : ℕ} (hh : 0 < h) (hk : 0 < k) (hr : r < k) :
    h * r / k < h := by
  rw [Nat.div_lt_iff_lt_mul hk]
  exact Nat.mul_lt_mul_of_pos_left hr hh

/-- A row of the lower lattice triangle contributes its triangular number. -/
theorem lattice_row {h k r : ℕ} (hh : 0 < h) (hk : 0 < k) (hr : r < k) :
    (∑ s ∈ Finset.range h, if s ≤ h * r / k then (s : ℝ) else 0) =
      ((h * r / k : ℕ) : ℝ) * ((h * r / k : ℕ) + 1) / 2 := by
  rw [sum_le_cut (fun s => (s : ℝ)) (floor_lt hh hk hr), sum_residue]
  push_cast
  ring

/-- A column counts the complementary upper triangle, retaining its s weight. -/
theorem lattice_column {h k s : ℕ} (hh0 : 0 < h) (hk : 0 < k) (hh : h.Coprime k)
    (hs : s < h) :
    (∑ r ∈ Finset.range k, if s ≤ h * r / k then (s : ℝ) else 0) =
      (s : ℝ) * ((k : ℝ) - 1 - (k * s / h : ℕ)) := by
  by_cases hs0 : s = 0
  · simp [hs0]
  have hspos : 0 < s := Nat.pos_of_ne_zero hs0
  have hc : k * s / h < k := floor_lt hk hh0 hs
  calc
    _ = ∑ r ∈ Finset.range k, if k * s / h < r then (s : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      simp only [lattice_cut_complement hh0 hk hh (Finset.mem_range.mp hr) hspos]
    _ = (∑ r ∈ Finset.range k, (s : ℝ)) - ∑ r ∈ Finset.range (k * s / h + 1), (s : ℝ) :=
      sum_gt_cut (fun _ => (s : ℝ)) hc
    _ = _ := by simp; ring

/-- Finite weighted lattice reciprocity, before eliminating floor moments. -/
theorem weighted_lattice {h k : ℕ} (hh0 : 0 < h) (hk : 0 < k) (hh : h.Coprime k) :
    (∑ r ∈ Finset.range k, ((h * r / k : ℕ) : ℝ) ^ 2) +
      (∑ r ∈ Finset.range k, (h * r / k : ℕ) : ℝ) +
        2 * (∑ s ∈ Finset.range h, (s : ℝ) * (k * s / h : ℕ)) =
          ((k : ℝ) - 1) * h * (h - 1) := by
  have he : (∑ r ∈ Finset.range k, ((h * r / k : ℕ) : ℝ) ^ 2) +
      (∑ r ∈ Finset.range k, (h * r / k : ℕ) : ℝ) =
      2 * (∑ r ∈ Finset.range k, ∑ s ∈ Finset.range h,
        if s ≤ h * r / k then (s : ℝ) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [lattice_row hh0 hk (Finset.mem_range.mp hr)]
    ring
  rw [he, Finset.sum_comm]
  have hcols : (∑ s ∈ Finset.range h, ∑ r ∈ Finset.range k,
      if s ≤ h * r / k then (s : ℝ) else 0) =
      ∑ s ∈ Finset.range h, (s : ℝ) * ((k : ℝ) - 1 - (k * s / h : ℕ)) := by
    apply Finset.sum_congr rfl
    intro s hs
    exact lattice_column hh0 hk hh (Finset.mem_range.mp hs)
  rw [hcols]
  have hs : (∑ s ∈ Finset.range h, (s : ℝ) * ((k : ℝ) - 1 - (k * s / h : ℕ))) =
      ((k : ℝ) - 1) * (∑ s ∈ Finset.range h, (s : ℝ)) -
        (∑ s ∈ Finset.range h, (s : ℝ) * (k * s / h : ℕ)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    ring
  rw [hs, sum_residue]
  ring

end RNotes.PartIII.Chapter06.DedekindResidues



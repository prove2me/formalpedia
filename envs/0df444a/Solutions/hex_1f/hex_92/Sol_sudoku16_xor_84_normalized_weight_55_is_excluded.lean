-- Prove2me | solution 1 for sudoku16_xor_84_normalized_weight_55_is_excluded
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T20:02:07.921984+00:00
-- url     : https://prove2.me/submissions/68de669f-5249-4a76-86e0-ce4b72937456
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case
import Theorems.hex_47.hex_66.Thm_sudoku16_xor_weight55_two_cell_trace_bound

open Xor84PublicCases.Sudoku81 Xor84PublicCases.Xor84Global
open Xor84PublicCases.Xor84Incidence Xor84PublicCases.Xor84ShortPanel
open Xor84PublicCases.Xor84Hitting

theorem solution : sudoku16_xor_84_normalized_case 52 := by
  change ∀ s : Finset Cell, s.card = 84 → Normalized 55 s → ¬ Counterexample s
  intro s _ normalized bad
  obtain ⟨sizes, anchored⟩ := normalized
  let heavy : Pair := (1, 1)
  let rows : Pair → Finset Pair := fun k => if k = heavy then ∅ else selected s true k
  let omitted : Finset Pair := Finset.univ \ selected s true heavy
  have profile : ∀ k : Pair, 5 + (marks 55).count k =
      (if k = heavy then 8 else if k = (0, 0) then 6 else 5) := by decide
  have cap (k : Pair) (hk : k ≠ heavy) :
      (rows k).card ≤ if k = (0, 0) then 6 else 5 := by
    simp [rows, hk, sizes, profile]
  have anchorKey : anchor 55 = (0, 2) := by decide
  have anchorLight : ((0, 2) : Pair) ≠ heavy := by decide
  have anchorMem (j : Pair) : j ∈ rows (0, 2) ↔ canonical.testBit (pairIndex j) = true := by
    rw [anchorKey] at anchored
    simpa [rows, anchorLight, selected, slot] using anchored j.1 j.2
  let diag (j : Pair) := xor4 j.1 j.2
  let holes (d : Q) := omitted.filter fun j => diag j = d
  have onDiag (d : Q) (j : Pair) (hj : j ∈ holes d) : diag j = d :=
    (Finset.mem_filter.mp hj).2
  have bound : (∑ d : Q, (holes d).card) ≤ 7 := by
    apply sudoku16_xor_weight55_two_cell_trace_bound rows
      (by simp [rows, heavy]) cap anchorMem holes onDiag
    intro diagonal mask listed offset missedOutside trace _ contained
    obtain ⟨⟨a,b,c,d⟩, clue, hit⟩ := bad.1 mask listed offset
    by_cases key : (a,d) = heavy
    · have inPanel : (b,c) ∈ selected s true heavy := by
        simpa [← key, selected, slot] using clue
      have inTrace : (b,c) ∈ trace := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change mask.testBit (idx (shift (slot true heavy (b,c)) offset)) = true
        rw [← key]
        exact hit
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (contained inTrace)).1).2 inPanel
    · have inRow : (b,c) ∈ rows (a,d) := by
        simpa [rows, key, selected, slot] using clue
      exact missedOutside (a,d) (b,c) inRow (by simpa [slot] using hit)
  have eight : (selected s true heavy).card = 8 := by simp [sizes, profile]
  have total : (Finset.univ : Finset Pair).card = 16 := by decide
  have complement : omitted.card = 8 := by
    change (Finset.univ \ selected s true heavy).card = 8
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), total, eight]
  have partition : omitted.card = ∑ d : Q, (holes d).card :=
    Finset.card_eq_sum_card_fiberwise (f := diag) (fun _ _ => Finset.mem_univ _)
  omega

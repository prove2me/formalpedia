-- Prove2me | solution 1 for Besicovitch.Example.cell_subset_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:40.68687+00:00
-- url     : https://prove2.me/submissions/e5b9c3cc-a899-4b92-a76f-4fa9387c634d

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Theorems.hex_55.hex_b7.Thm_Besicovitch_Example_cellIndex_eq_of_le
public import Theorems.hex_37.hex_ae.Thm_Besicovitch_Example_mem_cell_iff


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {m n : ℕ} (hmn : m ≤ n) {i j : ℤ} {x : ℝ}
    (hx : x ∈ cell n j) (hx' : x ∈ cell m i) : cell n j ⊆ cell m i := by
  intro y hy
  rw [mem_cell_iff] at hx hx' hy ⊢
  rw [← hx']
  exact cellIndex_eq_of_le hmn (hy.trans hx.symm)
end Besicovitch.Example

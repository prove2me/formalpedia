-- Prove2me | solution 1 for Besicovitch.Example.disjoint_hole_avoid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:42.884288+00:00
-- url     : https://prove2.me/submissions/c1d0de5e-38ad-4619-95ad-095d29aa47dc

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
attribute [local simp] Besicovitch.Example.graphMap_apply_one
attribute [local simp] Besicovitch.Example.graphMap_apply_zero



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (L : ℝ) (m : ℕ) (k : ℤ) : Disjoint (hole L m k) (avoid L m) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [hole, mem_Ioo] at hx
  have h := hx' k
  have : |x - gridPoint m k| < margin L m := by rw [abs_lt]; constructor <;> linarith
  linarith
end Besicovitch.Example

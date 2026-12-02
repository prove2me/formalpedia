-- Prove2me | solution 1 for Besicovitch.Example.two_mul_margin_div_cellLength
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:17.835986+00:00
-- url     : https://prove2.me/submissions/0cc050dd-815d-4a17-aa55-47e30956b123

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {L : ℝ} (hL : 0 ≤ L) {m : ℕ} (hm : 1 ≤ m) :
    2 * margin L m / cellLength m = 1 / (m * (L + 1)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos := cellLength_pos m
  have hL1 : (0 : ℝ) < L + 1 := by linarith
  unfold margin
  field_simp
end Besicovitch.Example

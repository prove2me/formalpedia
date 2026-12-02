-- Prove2me | solution 1 for Besicovitch.Example.tendsto_margin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:47.03432+00:00
-- url     : https://prove2.me/submissions/c975fe42-8f98-47bb-a7c5-858dc4840fdf

module
public import Definitions.hex_0c.hex_10.Def_Besicovitch_Example_Avoid
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos
public import Theorems.hex_02.hex_cf.Thm_Besicovitch_Example_margin_pos
public import Theorems.hex_64.hex_0a.Thm_Besicovitch_Example_tendsto_cellLength


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (L : ℝ) (hL : 0 ≤ L) : Tendsto (margin L) atTop (𝓝 0) := by
  refine squeeze_zero' ((eventually_ge_atTop 1).mono fun n hn ↦ (margin_pos hL hn).le)
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) tendsto_cellLength
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ 2 * n * (L + 1) := by nlinarith
  exact div_le_self (cellLength_pos n).le h2
end Besicovitch.Example

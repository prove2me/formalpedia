-- Prove2me | solution 1 for Besicovitch.Example.abs_besicovitchFun_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:24.439624+00:00
-- url     : https://prove2.me/submissions/15a6c31e-11ad-4eac-9f7c-1ed621edeb32

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Theorems.hex_07.hex_40.Thm_Besicovitch_Example_squareWave_eq_of_cellIndex_eq
public import Theorems.hex_55.hex_b7.Thm_Besicovitch_Example_cellIndex_eq_of_le
public import Theorems.hex_ef.hex_19.Thm_Besicovitch_Example_besicovitchFun_sub_eq
public import Theorems.hex_76.hex_ab.Thm_Besicovitch_Example_abs_tail_le

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {n : ℕ} {x y : ℝ} (h : cellIndex n x = cellIndex n y) :
    |besicovitchFun x - besicovitchFun y| ≤ 4 * cellLength (n + 1) / (n + 1) := by
  rw [besicovitchFun_sub_eq n]
  have hzero : ∑ m ∈ range n, (squareWave (m + 1) x - squareWave (m + 1) y) = 0 := by
    refine sum_eq_zero fun m hm ↦ ?_
    rw [squareWave_eq_of_cellIndex_eq (cellIndex_eq_of_le (by simpa using hm) h), sub_self]
  rw [hzero, zero_add]
  exact abs_tail_le n x y
end Besicovitch.Example

-- Prove2me | solution 1 for Besicovitch.Example.diam_graphMap_image_cell_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:59.871489+00:00
-- url     : https://prove2.me/submissions/7071ecf8-afeb-4dec-83f6-6a7c23835b2a

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_11.hex_60.Thm_Besicovitch_Example_dist_graphMap
public import Theorems.hex_37.hex_ae.Thm_Besicovitch_Example_mem_cell_iff
public import Theorems.hex_0a.hex_47.Thm_Besicovitch_Example_abs_besicovitchFun_sub_le
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos
public import Theorems.hex_93.hex_76.Thm_Besicovitch_Example_cellLength_succ_le_of_pos

attribute [local simp] Besicovitch.Example.graphMap_apply_zero
attribute [local simp] Besicovitch.Example.graphMap_apply_one

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (i : ℤ) :
    Metric.ediam (graphMap '' cell n i) ≤ ENNReal.ofReal (2 * cellLength n) := by
  refine Metric.ediam_le ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [edist_dist, dist_graphMap]
  refine ENNReal.ofReal_le_ofReal ?_
  have hxy : cellIndex n x = cellIndex n y := by
    rw [mem_cell_iff] at hx hy; rw [hx, hy]
  have h1 : |x - y| < cellLength n := by
    -- both lie in an interval of length `cellLength n`
    simp only [cell, mem_Ico] at hx hy
    rw [abs_lt]; constructor <;> nlinarith
  have h2 := abs_besicovitchFun_sub_le hxy
  have h3 : 4 * cellLength (n + 1) / (n + 1) ≤ cellLength n := by
    have hr := cellLength_succ_le_of_pos hn
    have hpos' := cellLength_pos (n + 1)
    have hn' : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc 4 * cellLength (n + 1) / (n + 1) ≤ 4 * cellLength (n + 1) :=
          div_le_self (by linarith) hn'
      _ ≤ cellLength n := by linarith
  have hpos := cellLength_pos n
  have ha : (x - y) ^ 2 ≤ cellLength n ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
  have hb : (besicovitchFun x - besicovitchFun y) ^ 2 ≤ cellLength n ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h2.trans h3) 2
  calc √((x - y) ^ 2 + (besicovitchFun x - besicovitchFun y) ^ 2)
      ≤ √((2 * cellLength n) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = 2 * cellLength n := Real.sqrt_sq (by positivity)
end Besicovitch.Example

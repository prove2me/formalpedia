-- Prove2me | solution 1 for Besicovitch.Example.eventually_ofReal_le_hausdorffMeasure_inter_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:41.737059+00:00
-- url     : https://prove2.me/submissions/d3eaa90b-89e5-49b0-b0eb-779739ec26e5

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_c8.hex_9e.Def_Besicovitch_Example_LowerDensity
public import Theorems.hex_cc.hex_f9.Thm_Besicovitch_Example_exists_cellLength_lt_le
public import Theorems.hex_8f.hex_b7.Thm_Besicovitch_Example_dist_graphMap_lt
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
public import Theorems.hex_ec.hex_31.Thm_Besicovitch_Example_mem_cell_cellIndex
public import Theorems.hex_37.hex_ae.Thm_Besicovitch_Example_mem_cell_iff
public import Theorems.hex_7d.hex_5b.Thm_Besicovitch_Example_volume_le_hausdorffMeasure_graphMap_image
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
theorem _root_.solution {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (θ * r) ≤ μH[1] (besicovitchSet ∩ Metric.ball (graphMap x) r) := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hs : 0 < 1 - θ := by linarith
  -- a level beyond which `4 / (n + 1) ≤ 1 - θ`
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (4 / (1 - θ))
  have hn₀' : 4 / ((n₀ : ℝ) + 1) ≤ 1 - θ := by
    rw [div_lt_iff₀ hs] at hn₀
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- all the smallness conditions hold below `r₀`
  have hr₀pos : 0 < min (cellLength n₀) (min x (1 - x)) := by
    simp only [lt_min_iff]
    exact ⟨cellLength_pos n₀, hx0, by linarith⟩
  filter_upwards [Ioo_mem_nhdsGT hr₀pos] with r hr
  obtain ⟨hr0, hrr₀⟩ := hr
  have hr1 : r ≤ cellLength n₀ := hrr₀.le.trans (min_le_left _ _)
  have hrx : r < x := hrr₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrx' : r < 1 - x := hrr₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hθr' : θ * r ≤ r := mul_le_of_le_one_left hr0.le hθ1.le
  have hθr0 : 0 < θ * r := mul_pos hθ0 hr0
  -- the last level `n` with `r ≤ cellLength n`
  obtain ⟨n, hn₀n, hlt, hle⟩ := exists_cellLength_lt_le hr0 hr1
  have hn : 4 / ((n : ℝ) + 1) ≤ 1 - θ := by
    refine le_trans ?_ hn₀'
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn₀n
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hθr : θ * r ≤ cellLength n := hθr'.trans hle
  -- the part of the cell of `x` within `θ * r` of `x` is the interval `Ioo a b`
  have hxc := mem_cell_cellIndex n x
  simp only [cell, mem_Ico] at hxc
  obtain ⟨a, ha⟩ : ∃ a, a = max (x - θ * r) (cellIndex n x * cellLength n) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = min (x + θ * r) ((cellIndex n x + 1) * cellLength n) :=
    ⟨_, rfl⟩
  have ha1 : x - θ * r ≤ a := by rw [ha]; exact le_max_left _ _
  have ha2 : cellIndex n x * cellLength n ≤ a := by rw [ha]; exact le_max_right _ _
  have hb1 : b ≤ x + θ * r := by rw [hb]; exact min_le_left _ _
  have hb2 : b ≤ (cellIndex n x + 1) * cellLength n := by rw [hb]; exact min_le_right _ _
  -- its length is at least `θ * r`
  have hab : θ * r ≤ b - a := by
    rw [ha, hb]
    rcases le_total (x - θ * r) (cellIndex n x * cellLength n) with h1 | h1 <;>
      rcases le_total (x + θ * r) ((cellIndex n x + 1) * cellLength n) with h2 | h2
    · rw [max_eq_right h1, min_eq_left h2]; linarith
    · rw [max_eq_right h1, min_eq_right h2]; linarith
    · rw [max_eq_left h1, min_eq_left h2]; linarith
    · rw [max_eq_left h1, min_eq_right h2]; linarith
  -- the graph over it lies in the set and in the ball
  have hsub : graphMap '' Ioo a b ⊆ besicovitchSet ∩ Metric.ball (graphMap x) r := by
    rintro _ ⟨y, ⟨hya, hyb⟩, rfl⟩
    refine ⟨⟨y, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_comm]
    refine dist_graphMap_lt ⟨hθ0, hθ1⟩ hr0 hn hlt ?_ ?_
    · have hy : y ∈ cell n (cellIndex n x) := by
        simp only [cell, mem_Ico]; constructor <;> linarith
      exact (mem_cell_iff.mp hy).symm
    · rw [abs_lt]; constructor <;> linarith
  calc ENNReal.ofReal (θ * r) ≤ ENNReal.ofReal (b - a) := ENNReal.ofReal_le_ofReal hab
    _ = volume (Ioo a b) := Real.volume_Ioo.symm
    _ ≤ μH[1] (graphMap '' Ioo a b) := volume_le_hausdorffMeasure_graphMap_image _
    _ ≤ μH[1] (besicovitchSet ∩ Metric.ball (graphMap x) r) := measure_mono hsub
end Besicovitch.Example

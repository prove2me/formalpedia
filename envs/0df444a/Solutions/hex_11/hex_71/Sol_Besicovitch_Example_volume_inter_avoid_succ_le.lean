-- Prove2me | solution 1 for Besicovitch.Example.volume_inter_avoid_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:00.199161+00:00
-- url     : https://prove2.me/submissions/4d02c8db-2395-4866-a2f5-a5d583ae7011

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
public import Theorems.hex_6b.hex_4b.Thm_Besicovitch_Example_volume_ne_top_of_subset_Icc
public import Theorems.hex_d2.hex_6f.Thm_Besicovitch_Example_volume_inter_avoid_le
public import Theorems.hex_b9.hex_5c.Thm_Besicovitch_Example_Icc_subset_biUnion_cell
public import Theorems.hex_82.hex_c0.Thm_Besicovitch_Example_card_Icc_cellIndex_le
public import Theorems.hex_16.hex_d7.Thm_Besicovitch_Example_error_le
public import Theorems.hex_cb.hex_e5.Thm_Besicovitch_Example_cell_disjoint
public import Theorems.hex_02.hex_cf.Thm_Besicovitch_Example_margin_pos


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {L : ℝ} (hL : 0 ≤ L) (M : ℕ) {S : Set ℝ}
    (hS1 : S ⊆ Icc 0 1) (hS : ∀ i : ℤ, (S ∩ cell M i).OrdConnected) :
    (volume (S ∩ avoid L (M + 1))).toReal ≤
      (1 - 1 / (((M : ℝ) + 1) * (L + 1))) * (volume S).toReal + 4 * (1 / 2) ^ (M + 1) := by
  obtain ⟨I, hI⟩ : ∃ I : Finset ℤ, I = Finset.Icc (0 : ℤ) (cellIndex M 1) := ⟨_, rfl⟩
  have hm : 1 ≤ M + 1 := Nat.le_add_left 1 M
  have hμpos := margin_pos hL hm
  have hc0 : 0 ≤ 1 - 1 / (((M : ℝ) + 1) * (L + 1)) := by
    have : 1 / (((M : ℝ) + 1) * (L + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) M]
    linarith
  have hfin : ∀ i ∈ I, volume (S ∩ cell M i ∩ avoid L (M + 1)) ≠ ⊤ := fun i _ ↦
    volume_ne_top_of_subset_Icc ((inter_subset_left.trans inter_subset_left).trans hS1)
  have hfin2 : ∀ i ∈ I, volume (S ∩ cell M i) ≠ ⊤ := fun i _ ↦
    volume_ne_top_of_subset_Icc (inter_subset_left.trans hS1)
  -- the measure is at most the sum over the cells
  have hcover : S ∩ avoid L (M + 1) ⊆ ⋃ i ∈ I, (S ∩ cell M i ∩ avoid L (M + 1)) := by
    rintro x ⟨hxS, hxa⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (Icc_subset_biUnion_cell M (hS1 hxS))
    exact mem_iUnion₂.mpr ⟨i, hI ▸ hi, ⟨hxS, hxi⟩, hxa⟩
  have h1 : (volume (S ∩ avoid L (M + 1))).toReal ≤
      ∑ i ∈ I, (volume (S ∩ cell M i ∩ avoid L (M + 1))).toReal := by
    rw [← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin)
      ((measure_mono hcover).trans (measure_biUnion_finset_le I _))
  -- each cell loses the fraction `1 / ((M + 1) (L + 1))`
  have h2 : ∀ i ∈ I, (volume (S ∩ cell M i ∩ avoid L (M + 1))).toReal ≤
      (1 - 1 / (((M : ℝ) + 1) * (L + 1))) * (volume (S ∩ cell M i)).toReal +
        4 * margin L (M + 1) := fun i _ ↦ by
    have := volume_inter_avoid_le hL hm (hS i) (inter_subset_left.trans hS1)
    push_cast at this
    exact this
  -- the cells' measures add up to at most the measure of `S`
  have h3 : ∑ i ∈ I, (volume (S ∩ cell M i)).toReal ≤ (volume S).toReal := by
    rw [← ENNReal.toReal_sum hfin2]
    refine ENNReal.toReal_mono (volume_ne_top_of_subset_Icc hS1) ?_
    have hr : ∀ i ∈ I, volume (S ∩ cell M i) = (volume.restrict S) (cell M i) :=
      fun i _ ↦ by rw [Measure.restrict_apply (t := cell M i) measurableSet_Ico, inter_comm]
    have hU : (volume.restrict S) (⋃ i ∈ I, cell M i) =
        ∑ i ∈ I, (volume.restrict S) (cell M i) :=
      measure_biUnion_finset (fun i _ j _ hij ↦ cell_disjoint hij) fun i _ ↦ measurableSet_Ico
    rw [Finset.sum_congr rfl hr, ← hU]
    exact (measure_mono (subset_univ _)).trans (Measure.restrict_apply_univ S).le
  -- the number of cells times the error per cell
  have h4 : (I.card : ℝ) * (4 * margin L (M + 1)) ≤ 4 * (1 / 2) ^ (M + 1) := by
    have hc := card_Icc_cellIndex_le M
    rw [← hI] at hc
    have he := error_le hL M
    have h6 : (I.card : ℝ) * margin L (M + 1) ≤ (1 / cellLength M + 1) * margin L (M + 1) :=
      mul_le_mul_of_nonneg_right hc hμpos.le
    linarith
  calc (volume (S ∩ avoid L (M + 1))).toReal
      ≤ ∑ i ∈ I, (volume (S ∩ cell M i ∩ avoid L (M + 1))).toReal := h1
    _ ≤ ∑ i ∈ I, ((1 - 1 / (((M : ℝ) + 1) * (L + 1))) * (volume (S ∩ cell M i)).toReal +
          4 * margin L (M + 1)) := Finset.sum_le_sum h2
    _ = (1 - 1 / (((M : ℝ) + 1) * (L + 1))) * ∑ i ∈ I, (volume (S ∩ cell M i)).toReal +
          I.card * (4 * margin L (M + 1)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 - 1 / (((M : ℝ) + 1) * (L + 1))) * (volume S).toReal + 4 * (1 / 2) ^ (M + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left h3 hc0) h4
end Besicovitch.Example

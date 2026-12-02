-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unified_mesh_norm_integrals_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:20:03.641285+00:00
-- url     : https://prove2.me/submissions/05958fe1-c1b6-4ece-b834-01eb8121f059

module
public import Mathlib
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Theorems.hex_c1.hex_21.Thm_UnitaryProducts_PaperProof_unified_finite_integral_chain

set_option autoImplicit true
@[expose] public section
public section
open Set MeasureTheory Real
open scoped Topology BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1
namespace UnitaryProducts.PaperProof
theorem _root_.solution {F : ℝ → E}
    (hF : ContDiffOn ℝ 1 F J) {T : ℕ} (hT : 0 < T) :
    (∑ j ∈ Finset.range T,
      ‖∫ s in (j : ℝ) / T..((j : ℝ) + 1) / T, derivWithin F J s‖) ≤
      ∫ s in (0 : ℝ)..1, ‖derivWithin F J s‖ := by
  have htr : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hc : ContinuousOn (fun s ↦ ‖derivWithin F J s‖) J :=
    (hF.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm
  have hmem (j : ℕ) (hj : j ≤ T) : (j : ℝ) / T ∈ J :=
    ⟨by positivity, (div_le_one htr).mpr (by exact_mod_cast hj)⟩
  have hcell (j : ℕ) (hj : j < T) :
      IntervalIntegrable (fun s ↦ ‖derivWithin F J s‖) volume
        (j / T) ((j + 1 : ℕ) / T) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_succ j) htr.le)]
    exact hc.mono (Icc_subset_Icc (hmem j hj.le).1 (hmem (j + 1) hj).2)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ ↦ (j : ℝ) / T) hcell
  calc
    _ ≤ ∑ j ∈ Finset.range T,
        ∫ s in (j : ℝ) / T..((j + 1 : ℕ) : ℝ) / T,
          ‖derivWithin F J s‖ := by
      have hchain := unified_finite_integral_chain T (fun _ ↦ F)
        (fun j ↦ (j : ℝ) / T) (fun j ↦ ((j + 1 : ℕ) : ℝ) / T)
        (fun _ _ ↦ hF) (fun j hj ↦ hmem j hj.le) (fun j hj ↦ hmem (j + 1) hj)
        (fun j _ ↦ div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.le_succ j) htr.le)
      simpa only [Nat.cast_add, Nat.cast_one] using hchain.2
    _ = _ := by simpa only [Nat.cast_zero, zero_div, div_self htr.ne'] using hsum
end UnitaryProducts.PaperProof

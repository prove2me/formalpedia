-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_clipped_grid_unique
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:07:24.965017+00:00
-- url     : https://prove2.me/submissions/fd87cc2e-5e31-48f7-be9f-e7cce72a67d9

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
import Theorems.hex_db.hex_cd.Thm_AvramDividend_Classical_avram_locmoll_band_uniform_grid_properties
import Theorems.hex_35.hex_83.Thm_Kyprianou_Ch04_kw47_grid_cell_exists_unique
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    (H θ : ℝ≥0) (hθ : θ ≤ H) (m : ℕ → ℕ) :
    let v : ℕ → ℕ → ℝ≥0 := fun n i => min ((i : ℝ≥0) * H / ((m n : ℝ≥0) + 1)) θ
    ∀ n t, t ∈ Ioc (0 : ℝ) (θ : ℝ) →
      ∃ i ∈ Finset.range (m n + 1), t ∈ Ioc (v n i : ℝ) (v n (i+1) : ℝ) ∧
      ∀ j ∈ Finset.range (m n + 1), t ∈ Ioc (v n j : ℝ) (v n (j+1) : ℝ) → j = i := by 
  dsimp only
  intro n t ht
  obtain ⟨hmono,hzero,hend⟩ := avram_locmoll_band_uniform_grid_properties H m
  let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * H / ((m n : ℝ≥0) + 1)) θ
  have hv : Monotone v := fun a b hab => min_le_min (hmono n hab) le_rfl
  have h0 : v 0 = 0 := by simp [v]
  have hN : v (m n + 1) = θ := by
    have he : ((m n + 1 : ℕ) : ℝ≥0) * H / ((m n : ℝ≥0) + 1) = H := hend n
    change min (((m n + 1 : ℕ) : ℝ≥0) * H / ((m n : ℝ≥0) + 1)) θ = θ
    rw [he, min_eq_right hθ]
  have hvr : Monotone (fun i => (v i : ℝ)) := fun a b hab => NNReal.coe_le_coe.mpr (hv hab)
  apply Kyprianou.Ch04.kw47_grid_cell_exists_unique (fun i => (v i : ℝ)) hvr
  simpa only [h0,hN,NNReal.coe_zero] using ht

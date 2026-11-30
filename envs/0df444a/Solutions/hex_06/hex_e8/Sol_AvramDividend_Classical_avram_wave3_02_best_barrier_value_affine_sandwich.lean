-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave3_02_best_barrier_value_affine_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-30T18:22:09.369251+00:00
-- url     : https://prove2.me/submissions/24eb49e1-b7fb-44ed-ae88-02c12b3f91b2

import Mathlib.Data.ENNReal.Real
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_96.hex_d6.Thm_AvramDividend_Classical_avram_wave3_02_best_barrier_value_mono
import Theorems.hex_d2.hex_09.Thm_AvramDividend_Classical_avram_wave3_02_best_barrier_value_ge_initial_capital
import Theorems.hex_0e.hex_6d.Thm_AvramDividend_Classical_avram_wave3_02_all_barrier_supremum_bound
import Mathlib.MeasureTheory.MeasurableSpace.Defs

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

/-- Complete source-faithful best-constant-barrier valuation growth:
monotonicity in initial capital and an affine two-sided envelope. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    ∃ C : ℝ, 0 < C ∧
      MonotoneOn (fun x : ℝ =>
        ⨆ a : ℝ, ⨆ (_ : 0 ≤ a),
          dividendValue X q x (barrierStrategy X x a)) (Ici 0) ∧
      ∀ x : ℝ, 0 ≤ x →
        ENNReal.ofReal x ≤
          (⨆ a : ℝ, ⨆ (_ : 0 ≤ a),
            dividendValue X q x (barrierStrategy X x a)) ∧
        (⨆ a : ℝ, ⨆ (_ : 0 ≤ a),
            dividendValue X q x (barrierStrategy X x a)) ≤
          ENNReal.ofReal x + ENNReal.ofReal C := by
  obtain ⟨C, hC, hupper⟩ :=
    avram_wave3_02_all_barrier_supremum_bound X hX q hq W hW
  refine ⟨C, hC, ?_, ?_⟩
  · exact avram_wave3_02_best_barrier_value_mono X hX q hq W hW
  · intro x hx
    exact ⟨avram_wave3_02_best_barrier_value_ge_initial_capital
      X hX q hq W hW x hx, hupper x hx⟩

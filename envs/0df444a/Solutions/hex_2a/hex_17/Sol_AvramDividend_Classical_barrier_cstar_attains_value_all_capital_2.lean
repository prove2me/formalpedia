-- Prove2me | solution 2 for AvramDividend.Classical.barrier_cstar_attains_value_all_capital
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-07T11:36:54.552446+00:00
-- url     : https://prove2.me/submissions/e8312f12-4974-4b48-ba4c-47c8cf1403f4

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_b3.hex_69.Thm_AvramDividend_Classical_barrier_cstar_attains_value_below_barrier
import Theorems.hex_a1.hex_4f.Thm_AvramDividend_Classical_barrier_cstar_attains_value_above_barrier

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hc : cstar W < ⊤) :
    ∀ x : ℝ, 0 ≤ x →
      IsAdmissibleLe X x (cstar W) (barrierStrategy X x (cstar W).toReal) ∧
        dividendValue X q x (barrierStrategy X x (cstar W).toReal) =
          ENNReal.ofReal (vcstar W x) := by
  intro x hx
  by_cases hxa : x ≤ (cstar W).toReal
  · exact
      AvramDividend.Classical.barrier_cstar_attains_value_below_barrier
        X hX q hq W hW hc x hx hxa
  · have hax : (cstar W).toReal < x := lt_of_not_ge hxa
    exact
      AvramDividend.Classical.barrier_cstar_attains_value_above_barrier
        X hX q hq W hW hc x hax

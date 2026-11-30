-- Prove2me | solution 3 for AvramDividend.Classical.chat04_unbounded_two_sided_exit_expectation_scale_identity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-27T23:54:26.256662+00:00
-- url     : https://prove2.me/submissions/114a61d1-bdc2-49fc-b91b-6db23af4c2d3

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Theorems.hex_5b.hex_55.Thm_AvramDividend_Classical_chat04_strict_two_sided_exit_terminal_payoff_factorisation_unbounded
import Theorems.hex_be.hex_9d.Thm_AvramDividend_Classical_chat04_unbounded_stopped_scale_harmonicity_general_reserve

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hnbv : ¬ X.BoundedVariation)
    (a x : ℝ) (ha : 0 < a) (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    twoSidedExitExpectation X q a x * ENNReal.ofReal (W a) =
      ENNReal.ofReal (W x) := by
  have hFac :=
    AvramDividend.Classical.chat04_strict_two_sided_exit_terminal_payoff_factorisation_unbounded
      X hnbv q hq W hW a x hxa
  have hHarm :=
    AvramDividend.Classical.chat04_unbounded_stopped_scale_harmonicity_general_reserve
      X hnbv q hq W hW a x hxa
  exact hFac.symm.trans hHarm

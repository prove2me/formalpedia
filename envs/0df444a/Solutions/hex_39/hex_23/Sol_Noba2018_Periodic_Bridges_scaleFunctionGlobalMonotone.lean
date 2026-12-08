-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.scaleFunctionGlobalMonotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:52:17.800525+00:00
-- url     : https://prove2.me/submissions/c6a29ba8-4d72-430d-9f2e-b46e52e3e0d5

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
open AvramDividend.Classical MeasureTheory Set
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (W : ℝ → ℝ)
    (hW : IsScaleFunction L q W) : Monotone W := by
  intro x y hxy
  by_cases hx : 0 ≤ x
  · exact hW.2.2.2.1 hx (hx.trans hxy) hxy
  · rw [hW.1 x (lt_of_not_ge hx)]
    by_cases hy : 0 ≤ y
    · exact hW.2.1 y hy
    · rw [hW.1 y (lt_of_not_ge hy)]

-- Prove2me | solution 1 for Noba2021.Bridges.classicalCoreUpperExitScaleC1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:44:18.411985+00:00
-- url     : https://prove2.me/submissions/d0a8431d-325a-43cc-80c2-03fddaf00807

import Theorems.hex_9d.hex_6e.Thm_Noba2021_Bridges_classicalCoreDiscountedExitPayoffs
import Theorems.hex_cf.hex_45.Thm_Noba2018_Periodic_two_sided_exit
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P F)
    (hL : Noba2018.Periodic.RiskModel L) (q r a : ℝ) (hq : 0<q) (hr : 0<r) (ha : 0<a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W) (hV : IsScaleFunction L (q+r) V)
    (hPos : ∀ t>0, 0<W t) (hC : ContDiffOn ℝ 1 W (Ioi 0)) :
    ContDiffOn ℝ 1 (fun x =>
      let U := firstAbove (fun t w => x+L.X t w) a
      let D := firstBelow (fun t w => x+L.X t w) 0
      ∫ ω, if U ω<D ω then disc q (U ω) else 0 ∂P) (Ioo 0 a) := by
  refine ((hC.mono (show Ioo (0:ℝ) a⊆Ioi 0 from fun _ hx => hx.1)).div_const (W a)).congr ?_
  intro x hx
  have H := (Noba2021.Bridges.classicalCoreDiscountedExitPayoffs L q a x hq hx).1
  rw [(Noba2018.Periodic.two_sided_exit L hL q r hq hr W V hW hV a ha x ⟨hx.1.le,hx.2.le⟩).1,
    ENNReal.toReal_ofReal (div_nonneg (hPos x hx.1).le (hPos a ha).le)] at H
  exact H

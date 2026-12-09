-- Prove2me | solution 1 for Noba2021.Bridges.classicalCoreHeadFromOriginalPaths
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:42:37.828672+00:00
-- url     : https://prove2.me/submissions/f7505c48-4ed0-47b4-8385-8851b4aaf2ea

import Theorems.hex_ed.hex_e5.Thm_Noba2021_Bridges_measurableIntegralCompletion
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ≥0 → ℝ)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
    (N : SpectrallyNegativeLevy P.completion F) (hN : ∀ᵐ w ∂P.completion, ∀ t,N.X t w=Y w t)
    (a q x : ℝ) (hq : 0 < q)
    (U D : Ω → WithTop ℝ≥0)
    (hUD : ∀ᵐ w ∂P, U w=firstAbove (fun t (_ : Unit) => x+Y w t) a () ∧
      D w=firstBelow (fun t (_ : Unit) => x+Y w t) 0 ())
    (hU : Measurable U) (hD : Measurable D)
    (i : Bool) :
    let V (u d : WithTop ℝ≥0) := if i then (if u < d then disc q u else 0)
      else (if d < u then disc q d else 0)
    (∫ w,V (U w) (D w) ∂P)=
      ∫ ω,V (firstAbove (fun t w => x+N.X t w) a ω) (firstBelow (fun t w => x+N.X t w) 0 ω) ∂P.completion := by
  let V (u d : WithTop ℝ≥0) := if i then (if u < d then disc q u else 0)
    else (if d < u then disc q d else 0)
  have hC := (Noba2021.Bridges.discountContinuous q hq).measurable
  have hM : Measurable (fun w => V (U w) (D w)) := by
    cases i
    · change Measurable (fun w => if D w < U w then disc q (D w) else 0)
      apply Measurable.ite (measurableSet_lt hD hU) _ measurable_const
      exact hC.comp hD
    · change Measurable (fun w => if U w < D w then disc q (U w) else 0)
      apply Measurable.ite (measurableSet_lt hU hD) _ measurable_const
      exact hC.comp hU
  change _=_
  rw [← Noba2021.Bridges.measurableIntegralCompletion P _ hM]
  apply integral_congr_ae
  have hUD' : ∀ᵐ w ∂P.completion, U w=firstAbove (fun t (_ : Unit) => x+Y w t) a () ∧
      D w=firstBelow (fun t (_ : Unit) => x+Y w t) 0 () := hUD
  filter_upwards [hUD',hN] with w hD hY
  congr 1
  · rw [hD.1,firstAbove,firstAbove]
    simp only [hY]
  · rw [hD.2,firstBelow,firstBelow]
    simp only [hY]

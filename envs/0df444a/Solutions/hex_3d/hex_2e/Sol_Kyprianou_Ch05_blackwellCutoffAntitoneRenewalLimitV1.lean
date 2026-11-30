-- Prove2me | solution 1 for Kyprianou.Ch05.blackwellCutoffAntitoneRenewalLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:01:00.119933+00:00
-- url     : https://prove2.me/submissions/f1c60e94-e8bc-430e-b3b7-731068ddf707

import Theorems.hex_a8.hex_70.Thm_Kyprianou_Ch05_keyRenewalFromBlackwellMeasurableDRI
import Theorems.hex_04.hex_99.Thm_Kyprianou_Ch05_blackwellUniformTruncatedIntervalBound
import Theorems.hex_2e.hex_b3.Thm_Kyprianou_Ch05_boundedFunctionDRIFromOscillation
import Theorems.hex_1c.hex_2c.Thm_Kyprianou_Ch05_boundedCutoffAntitoneOscillation
import Mathlib
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
/-- Apply the key renewal theorem to an integrable monotone cutoff. -/
theorem solution
    (V : Measure Real) (mu : Real) (hmu : 0 < mu)
    (hfinite : ∀ x : Real, V (Icc 0 x) ≠ ⊤)
    (hBlackwell : ∀ d : Real, 0 < d →
      Tendsto (fun x : Real => (V (Ioc x (x+d))).toReal)
        atTop (nhds (d/mu)))
    (g : Real → Real) (hg : Antitone g)
    (hn : ∀ t, 0 ≤ g t) (hb : ∀ t, g t ≤ 1)
    (y : Real) (hi : Integrable (fun t : Real => if y < t then g t else 0)) :
    Tendsto
      (fun x : Real => ∫ v in Icc 0 x, (if y < x-v then g (x-v) else 0) ∂V)
      atTop (nhds ((∫ t in Ici 0, (if y < t then g t else 0) ∂volume) / mu)) := by
  have hm : Measurable (fun t : Real => if y < t then g t else 0) :=
    hg.measurable.piecewise measurableSet_Ioi measurable_const
  have hdri : DirectlyRiemannIntegrable (fun t : Real => if y < t then g t else 0) := by
    apply boundedFunctionDRIFromOscillation _ hi
    · intro t
      split <;> first | exact hn t | exact le_rfl
    · intro t
      split <;> first | exact hb t | norm_num
    · exact fun d hd => boundedCutoffAntitoneOscillation g hg hn hb y d hd
  exact keyRenewalFromBlackwellMeasurableDRI V mu hmu hfinite hBlackwell
    (blackwellUniformTruncatedIntervalBound V mu hmu hfinite hBlackwell)
    _ hm hdri

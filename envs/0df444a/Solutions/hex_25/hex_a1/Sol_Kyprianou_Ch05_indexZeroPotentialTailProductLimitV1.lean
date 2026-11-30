-- Prove2me | solution 1 for Kyprianou.Ch05.indexZeroPotentialTailProductLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:49:06.757537+00:00
-- url     : https://prove2.me/submissions/bc099870-7c7e-4cc7-af4f-aab801036b40

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- At index zero the potential-tail product tends to one. -/
theorem solution (U Pi : Measure Real) (Phi : Real → Real) (l : Filter Real)
    (hp : ∀ᶠ x in l, 0 < x) (hPhi : ∀ s : Real, 0 < s → 0 < Phi s)
    (a m : Real) (ha : 0 < a) (hm : 0 < m)
    (hU : Tendsto (fun x : Real => (U (Icc 0 (a*x))).toReal * Phi (1/x)) l (nhds 1))
    (hPi : Tendsto (fun x : Real => (Pi (Ioi ((1+m)*x))).toReal / Phi (1/x))
      l (nhds 1)) :
    Tendsto (fun x : Real => (U (Icc 0 (a*x))).toReal *
      (Pi (Ioi ((1+m)*x))).toReal) l (nhds 1) := by
  have h := hU.mul hPi
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [hp] with x hx
  have hn := (hPhi (1/x) (one_div_pos.mpr hx)).ne'
  field_simp [hn]

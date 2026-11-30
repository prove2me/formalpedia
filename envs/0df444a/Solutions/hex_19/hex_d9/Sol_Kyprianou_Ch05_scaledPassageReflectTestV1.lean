-- Prove2me | solution 1 for Kyprianou.Ch05.scaledPassageReflectTestV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:53:27.465972+00:00
-- url     : https://prove2.me/submissions/701f2156-3982-49cc-9a30-df709f504359

import Theorems.hex_08.hex_1a.Thm_Kyprianou_Ch05_unkilledPassageFinite_nullMeasurable
import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- Change from overshoot and undershoot test coordinates to prelevel and overshoot. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal) (hKilled : IsKilledSubordinator P Y death 0)
    (x : Real) (hx : 0 < x) (f : Real × Real → Real) :
    (∫ w in {w : Omega | PassageFinite Y death x w},
      f (Yleft (passageFiniteTime Y death x w) w / x,passageOvershoot Y death x w / x) ∂P) =
    scaledPassageTestExpectation P Y Yleft death x (fun p => f (1-p.2,p.1)) := by
  classical
  rw [← integral_indicator₀ (unkilledPassageFinite_nullMeasurable P Y death hKilled x)]
  unfold scaledPassageTestExpectation
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : PassageFinite Y death x w
  · rw [indicator_of_mem (show w ∈ {w : Omega | PassageFinite Y death x w} from hw),
      if_pos hw]
    congr 1
    apply Prod.ext
    · unfold passageUndershoot
      field_simp [hx.ne']
      <;> ring
    · rfl
  · rw [indicator_of_notMem (show w ∉ {w : Omega | PassageFinite Y death x w} from hw),
      if_neg hw]

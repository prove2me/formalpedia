-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.realLevyIndependentClockLeftContinuousV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:09:17.528691+00:00
-- url     : https://prove2.me/submissions/fb47536b-586d-47f1-924d-ba23c8dcf030

import Theorems.hex_df.hex_7f.Thm_Kyprianou_Ch06_Bridges_realLevyFixedTimeLeftContinuousV2
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_Bridges_independentClockSampledDifferenceLimitV2
import Theorems.hex_8c.hex_b3.Thm_Kyprianou_Ch06_Bridges_leftContinuityIffGridDifferenceV2
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Positivity
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- An independent positive random horizon is almost surely a continuity
time of the Lévy path. Countable bracketing grid differences avoid any
assumption of joint evaluation measurability on the full function space. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (e : Omega → NNReal) (he : Measurable e)
    (hpos : ∀ᵐ w ∂P, 0 < e w)
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    ∀ᵐ w ∂P, ContinuousWithinAt (fun s => X s w) (Iio (e w)) (e w) := by
  let d (n : Nat) : NNReal := 1 / ((n+1 : Nat) : NNReal)
  have hd (n : Nat) : 0 < d n := by dsimp [d]; positivity
  have hdl : Tendsto d atTop (𝓝 0) := by
    simpa [d] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := NNReal)
  let k (n : Nat) (t : NNReal) := Nat.ceil ((t : Real)/(d n : Real))
  let a (n : Nat) (t : NNReal) := k n t-1
  let s (n j : Nat) : NNReal := (j : NNReal)*d n
  have hk (n : Nat) : Measurable (k n) :=
    Nat.measurable_ceil.comp (measurable_id.coe_nnreal_real.div_const _)
  have ha (n : Nat) : Measurable (a n) :=
    (measurable_of_countable (fun j : Nat => j-1)).comp (hk n)
  have hf (t : NNReal) : ∀ᵐ w ∂P,
      Tendsto (fun n => X (s n (a n t)) w-X (s n (k n t)) w) atTop (𝓝 0) := by
    by_cases ht : t = 0
    · subst t
      exact Eventually.of_forall fun w => by simp [a,k,s]
    · have ht' : 0 < t := pos_iff_ne_zero.mpr ht
      filter_upwards [Bridges.realLevyFixedTimeLeftContinuousV2 P X hX t ht',
        hX.2.2.2.2] with w hl hc
      exact (Bridges.leftContinuityIffGridDifferenceV2 (fun r => X r w) t ht'
        d hd hdl (hc t).1 ((hc t).2.resolve_left ht)).mp hl
  have hlim := Bridges.independentClockSampledDifferenceLimitV2 P X e
    hX.1 he hind s a k ha hk hf
  filter_upwards [hlim,hpos,hX.2.2.2.2] with w hw hwe hc
  exact (Bridges.leftContinuityIffGridDifferenceV2 (fun r => X r w) (e w)
    hwe d hd hdl (hc (e w)).1 ((hc (e w)).2.resolve_left hwe.ne')).mpr hw

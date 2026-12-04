-- Prove2me | solution 1 for strictPrefixCoordinatesAtIndependentLevyHorizonV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:26:49.960895+00:00
-- url     : https://prove2.me/submissions/59e16de4-3cc5-4194-9083-baf295041b74

import Theorems.hex_a6.hex_f0.Thm_strictPrefixCoordinatesAtContinuousHorizonV1
import Theorems.hex_21.hex_97.Thm_Kyprianou_Ch06_Bridges_realLevyIndependentClockLeftContinuousV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Ω → ℝ)
    (hX : IsRealLevyProcess P X)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (e : Ω → NNReal) (he : Measurable e)
    (hpos : ∀ᵐ w ∂P, 0 < e w)
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set ℝ) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    ∀ᵐ w ∂P,
      sSup {h : ℝ | ∃ r : NNReal, r < e w ∧ h = X r w} =
        runningMaximum X (e w) w ∧
      sSup {r : NNReal | r < e w ∧ X r w = runningMaximum X r w} =
        lastEpochAtRunningMaximum X (e w) w ∧ Xleft (e w) w = X (e w) w := by
  have hCont := Kyprianou.Ch06.Bridges.realLevyIndependentClockLeftContinuousV2 P X hX e he hpos hind
  filter_upwards [hCont,hpos,hLeft,hX.2.2.2.2] with w hC hw₀ hL hPath
  have hRight (t : NNReal) : ContinuousWithinAt (fun u => X u w) (Ici t) t := (hPath t).1
  have hLin (t : NNReal) : ∃ l : ℝ, Tendsto (fun u => X u w) (𝓝[Iio t] t) (𝓝 l) := by
    by_cases ht : t = 0
    · subst t
      refine ⟨0,?_⟩
      simp
    · exact ⟨_,hL t (pos_of_ne_zero ht)⟩
  have hbRaw := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
    (fun u => X u w) (fun u => (hRight u).tendsto) hLin (e w)
  have hb : BddAbove ((fun u => X u w) '' Icc 0 (e w)) := by
    convert hbRaw using 1
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u.val,u.property,rfl⟩
  exact strictPrefixCoordinatesAtContinuousHorizonV1 X Xleft w (e w) hw₀ hb hC (hL (e w) hw₀)

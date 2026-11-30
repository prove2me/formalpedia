-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousMaximumClockInverseProportionality
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T04:54:53.983203+00:00
-- url     : https://prove2.me/submissions/73be3d93-4022-4c9d-bcf4-340c99e0ee62

import Theorems.hex_b3.hex_3d.Thm_Kyprianou_Ch06_continuousAdmissibleClocksIndistinguishablyProportional
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Evaluate indistinguishably proportional continuous clocks at a finite inverse level. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    IsRegularFor P X 0 (Set.Ici 0) →
    ∀ L L' : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X L →
      IsContinuousLocalTimeAtMaximum P F X L' →
      ∃ c : NNReal, 0 < c ∧
        ∀ᵐ omega ∂P, ∀ s : NNReal,
          (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | s < L t omega}) : WithTop NNReal) ≠ ⊤ →
          L' (WithTop.untopD 0 (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | s < L t omega}))) omega = c * s := by
  intro hreg L L' hL hL'
  let _ : P.IsComplete := Measure.isComplete_iff.mpr (fun A hA => hF.1.2 0 A (hComplete 0 A hA))
  have hAd (K : NNReal → Omega → NNReal) (hK : IsContinuousLocalTimeAtMaximum P F X K) :
      IsAdmissibleLocalTimeAtMaximum P F X K := by
    refine ⟨hK.1,hF.2,hK.2.1,?_,hK.2.2.2.1,hK.2.2.2.2,?_,?_⟩
    · filter_upwards [hK.2.2.1] with w hw
      exact ⟨fun t => hw.1.continuousAt.continuousWithinAt,hw.2.1,hw.2.2.2⟩
    · intro _
      exact hK.2.2.1.mono (fun w hw => ⟨hw.1,hw.2.2.1⟩)
    · intro hi
      unfold IsIrregularFor at hi
      unfold IsRegularFor at hreg
      rw [hreg] at hi
      exact (one_ne_zero hi).elim
  obtain ⟨c,hc,hprop⟩ := continuousAdmissibleClocksIndistinguishablyProportional
    P F X L L' hX (hAd L hL) (hAd L' hL')
    (hL.2.2.1.mono (fun w hw => ⟨hw.1,hw.2.2.1⟩))
    (hL'.2.2.1.mono (fun w hw => ⟨hw.1,hw.2.2.1⟩))
  refine ⟨c,hc,?_⟩
  filter_upwards [hprop,hL.2.2.1] with w hp hw
  intro s hs
  change inverseLocalTime L s w ≠ ⊤ at hs
  change L' ((inverseLocalTime L s w).untopD 0) w = c*s
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hs
  rw [← hu,WithTop.untopD_coe,hp u]
  rw [(WorkerC.continuousInverseRestart L w hw.2.1 hw.1 hw.2.2.1 s u hu.symm).1]

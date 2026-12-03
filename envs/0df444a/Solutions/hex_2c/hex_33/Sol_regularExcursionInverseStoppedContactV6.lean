-- Prove2me | solution 1 for regularExcursionInverseStoppedContactV6
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T22:22:19.25863+00:00
-- url     : https://prove2.me/submissions/543ecb75-e338-4a7f-bcd9-fc3f970d7d46

import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_8b.hex_e7.Thm_shiftedTailSurvivalContactV5
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hRegular : IsRegularFor P X 0 (Set.Ici (0 : Real))) :
    ∀ s : NNReal,
      IsStopTime F (excursionInverseClockV2 L s) ∧
      (∀ᵐ w ∂P, excursionInverseClockV2 L s w ≠ ⊤ ↔
        (s : WithTop NNReal) < totalLocalTimeV2 L w) ∧
      P {w | excursionInverseClockV2 L s w ≠ ⊤ ∧
        X ((excursionInverseClockV2 L s w).untopD 0) w ≠
          runningMaximum X ((excursionInverseClockV2 L s w).untopD 0) w} = 0 := by
  intro s
  have hR := hLocal.2.2.2.2.2.2.1 hRegular
  have hD := hLocal.2.2.2.1
  refine ⟨(inverseLocalTimeStoppingTimesComplete P F X L hLocal hComplete s).1, ?_, ?_⟩
  · filter_upwards [hR,hD] with w hr hd
    constructor
    · exact fun h => (shiftedTailSurvivalContactV5 L s w hr.1 hd.2.1 hr.2 h).1
    · intro hs
      unfold totalLocalTimeV2 at hs
      obtain ⟨u,hu⟩ := lt_iSup_iff.mp hs
      have hl : excursionInverseClockV2 L s w ≤ (u : WithTop NNReal) :=
        sInf_le ⟨u,WithTop.coe_lt_coe.mp hu,rfl⟩
      exact ne_top_of_le_ne_top WithTop.coe_ne_top hl
  · have he : ∀ᵐ w ∂P, excursionInverseClockV2 L s w ≠ ⊤ →
        X ((excursionInverseClockV2 L s w).untopD 0) w =
          runningMaximum X ((excursionInverseClockV2 L s w).untopD 0) w := by
      filter_upwards [hR,hD,hX.2.2.2.2] with w hr hd hx hfin
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hU : inverseLocalTime L s w = (u : WithTop NNReal) := hu.symm
      have hLevel := (shiftedTailSurvivalContactV5 L s w hr.1 hd.2.1 hr.2 hfin).2
      rw [← hu, WithTop.untopD_coe] at hLevel ⊢
      have hBound (t : NNReal) : BddAbove ((fun r => X r w) '' Icc 0 t) := by
        obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
          (fun r => X r w) (fun r => (hx r).1) (fun r => by
            rcases (hx r).2 with h | h
            · subst r
              exact ⟨X 0 w,by simp⟩
            · exact h) t
        exact ⟨b,fun y ⟨r,hr,hey⟩ => hey ▸ hb ⟨⟨r,hr⟩,rfl⟩⟩
      exact Kyprianou.Ch06.WorkerC.continuousInverseContact X L w
        (fun t => (hx t).1) hBound hd.2.1 hd.2.2 s u hU hLevel
    apply measure_mono_null _ (ae_iff.mp he)
    intro w hw h
    exact hw.2 (h hw.1)

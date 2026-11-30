-- Prove2me | solution 1 for Kyprianou.Ch06.canonicalIndexedExcursionTerminalNonnegativeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:47:17.39663+00:00
-- url     : https://prove2.me/submissions/5f84268e-8266-49e4-93ad-715ebc90ce9b

import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open ProbabilityTheory Set
open Kyprianou.Ch06

/-- Nonnegative finite excursion recovery height. -/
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
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    ∀ᵐ omega ∂P, ∀ s : NNReal, ∀ z : ExcursionMarkDataV2,
      indexedExcursionDataV2 X L s omega = some z →
      (z.2.1 ≠ ⊤ → 0 ≤ z.1 (z.2.1.untopD 0)) := by
  filter_upwards [hX.2.2.2.2] with w hw
  have hcad : IsCadlag (fun t : NNReal => X t w) := by
    intro t
    obtain ⟨hr, hl⟩ := hw t
    refine ⟨hr, ?_⟩
    rcases hl with ht | ⟨y, hy⟩
    · subst t
      exact ⟨0, by simp⟩
    · exact ⟨y, hy⟩
  have hbound (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
    simpa only [one_mul] using
      Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun u => X u w) hcad 1 t
  intro s z hz
  unfold indexedExcursionDataV2 at hz
  dsimp only at hz
  split at hz
  next hab =>
    injection hz with he
    subst z
    dsimp only
    intro hfin
    have hb : excursionInverseClockV2 L s w ≠ ⊤ := by
      intro h
      exact hfin (by simp [h])
    have ha : excursionInverseClockLeftV2 L s w ≠ ⊤ :=
      ne_of_lt (lt_of_lt_of_le hab le_top)
    have hle : (excursionInverseClockLeftV2 L s w).untopD 0 ≤
        (excursionInverseClockV2 L s w).untopD 0 := by
      obtain ⟨a, ha'⟩ := WithTop.ne_top_iff_exists.mp ha
      obtain ⟨b, hb'⟩ := WithTop.ne_top_iff_exists.mp hb
      rw [← ha', ← hb'] at hab ⊢
      simpa only [WithTop.untopD_coe, WithTop.coe_le_coe] using hab.le
    simp only [hb, if_false, WithTop.coe_ne_top, ne_eq, not_false_eq_true,
      true_and, WithTop.untopD_coe, le_refl, if_true]
    apply sub_nonneg.mpr
    unfold runningMaximum
    apply csSup_le
    · exact ⟨X 0 w, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact le_csSup (hbound _) ⟨u, ⟨hu.1, hu.2.trans hle⟩, rfl⟩
  next => contradiction

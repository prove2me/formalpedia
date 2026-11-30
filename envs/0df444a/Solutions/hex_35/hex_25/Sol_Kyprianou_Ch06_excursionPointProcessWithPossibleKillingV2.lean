-- Prove2me | solution 1 for Kyprianou.Ch06.excursionPointProcessWithPossibleKillingV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:37:07.617505+00:00
-- url     : https://prove2.me/submissions/8d6e8dc2-4cf2-4772-a1f8-4b317cb724c4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ff.hex_7d.Thm_Kyprianou_Ch06_canonicalExcursionConfigurationAEMeasurableV2
import Theorems.hex_68.hex_c1.Thm_Kyprianou_Ch06_canonicalIndexedExcursionDataValidV2
import Theorems.hex_aa.hex_23.Thm_Kyprianou_Ch06_canonicalTerminalExcursionInfiniteV2
import Theorems.hex_66.hex_87.Thm_Kyprianou_Ch06_canonicalExcursionStoppedPoissonLawV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_33.hex_c6.Thm_Kyprianou_Ch06_Bridges_liftValidIndexedExcursionV2
import Theorems.hex_21.hex_b4.Thm_Kyprianou_Ch06_Bridges_preterminalExcursionConfigurationCountableV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

/-- Theorem 6.15: genuine canonical excursion marks, including the terminal
infinite excursion, with a sigma-finite Poisson counting configuration.
The killed law is a joint law of the complete preterminal configuration,
lifetime and terminal mark; no finite-count restriction is imposed. -/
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
    let E := ExcursionMarkV2
    let config := preterminalExcursionConfigurationV2 X L
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let Einf : Set E := {z | excursionLifetimeV2 z = ⊤}
    let Marked := NNReal × E
    let State := Measure Marked × WithTop NNReal × Option E × Measure Marked
    let actual : Omega → WithTop NNReal × Option E × Measure Marked :=
      fun omega => (life omega, term omega, config omega)
    Measurable excursionLifetimeV2 ∧
    Measurable excursionDepthV2 ∧
    Measurable excursionTerminalHeightV2 ∧
    AEMeasurable actual P ∧
    (∀ᵐ omega ∂P, ∀ s : NNReal, ∀ z : ExcursionMarkDataV2,
      indexedExcursionDataV2 X L s omega = some z →
      ∃ m : E, m.val = z ∧ indexedExcursionV2 X L s omega = some m) ∧
    (∀ᵐ omega ∂P,
      ({a : Marked | 0 < a.1 ∧
        (a.1 : WithTop NNReal) < life omega ∧
        indexedExcursionV2 X L a.1 omega = some a.2}).Countable ∧
      (life omega ≠ ⊤ →
        ∃ m : E, term omega = some m ∧ excursionLifetimeV2 m = ⊤)) ∧
    ∃ n : Measure E, SigmaFinite n ∧ MeasurableSet Einf ∧
      n Einf < ⊤ ∧
      (∀ t : NNReal,
        P {omega | (t : WithTop NNReal) < life omega} =
          ENNReal.ofReal (Real.exp (-((n Einf).toReal) * (t : Real)))) ∧
      (P {omega | ∀ t : NNReal, X t omega = 0} = 1 →
        n = 0 ∧ ∀ᵐ omega ∂P,
          life omega = ⊤ ∧ term omega = none ∧ config omega = 0) ∧
      (P {omega | ¬ BddAbove (Set.range (fun t : NNReal => X t omega))} = 1 →
        n Einf = 0 ∧
        ∃ N : Omega → Measure Marked,
          (∀ᵐ omega ∂P, N omega = config omega) ∧
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
            ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) N) ∧
      (P {omega | BddAbove (Set.range (fun t : NNReal => X t omega))} = 1 →
        (P {omega | ∀ t : NNReal, X t omega = 0} ≠ 1 → 0 < n Einf) ∧
        ∃ (Q : Measure State) (hQ : IsProbabilityMeasure Q),
          letI : IsProbabilityMeasure Q := hQ
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 Q
            ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) (fun z => z.1) ∧
          (∀ᵐ z ∂Q, ∃ A : Set Marked,
            A.Countable ∧
            (∀ a ∈ A, 0 < a.1) ∧
            (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
            z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
            z.2.2.2 = z.1.restrict
              {a : Marked | (a.1 : WithTop NNReal) < z.2.1} ∧
            (if z.2.1 = ⊤ then
              z.2.2.1 = none ∧ ∀ a ∈ A, excursionLifetimeV2 a.2 ≠ ⊤
            else
              ∃ m : E, z.2.2.1 = some m ∧
                (z.2.1.untopD 0, m) ∈ A ∧ excursionLifetimeV2 m = ⊤ ∧
                ∀ a ∈ A, excursionLifetimeV2 a.2 = ⊤ →
                  z.2.1 ≤ (a.1 : WithTop NNReal))) ∧
          Measure.map actual P = Measure.map (fun z : State => z.2) Q) := by

  dsimp only
  obtain ⟨hm1, hm2, _hm3⟩ := Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hinst : (instMeasurableOptionExcursionV2 : MeasurableSpace (Option NNReal)) =
      instMeasurableSpaceOption_definitions := by
    apply MeasurableSpace.ext
    intro A
    unfold instMeasurableOptionExcursionV2 instMeasurableSpaceOption_definitions
    rw [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_comap]
    constructor
    · rintro ⟨B, hB, rfl⟩
      refine ⟨Sum.swap ⁻¹' B, ?_, ?_⟩
      · exact hB.preimage (measurable_fun_sum measurable_inr measurable_inl)
      · ext a
        cases a <;> rfl
    · rintro ⟨B, hB, rfl⟩
      refine ⟨Sum.swap ⁻¹' B, ?_, ?_⟩
      · exact hB.preimage (measurable_fun_sum measurable_inr measurable_inl)
      · ext a
        cases a <;> rfl
  have hm3' : @Measurable ExcursionMarkV2 (Option NNReal)
      instMeasurableSpaceExcursionMarkV2 instMeasurableSpaceOption_definitions
      excursionTerminalHeightV2 := by
    rw [← hinst]
    exact _hm3
  refine ⟨hm1, hm2, hm3', canonicalExcursionConfigurationAEMeasurableV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast, ?_, ?_, ?_⟩
  · filter_upwards [canonicalIndexedExcursionDataValidV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast] with w hw
    intro s z hz
    exact Bridges.liftValidIndexedExcursionV2 X L s w z hz (hw s z hz)
  · filter_upwards [canonicalTerminalExcursionInfiniteV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast] with w hw
    exact ⟨Kyprianou.Ch06.Bridges.preterminalExcursionConfigurationCountableV2 X L w, hw⟩
  · exact canonicalExcursionStoppedPoissonLawV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast


-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalExcursionRegenerativePoissonLawV2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:53:26.943589+00:00
-- url     : https://prove2.me/submissions/e7b9ea51-cff7-4a10-9603-aa274f10367c

import Theorems.hex_66.hex_87.Thm_Kyprianou_Ch06_canonicalExcursionStoppedPoissonLawV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06.Bridges

theorem _root_.solution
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
  exact (_root_.Kyprianou.Ch06.canonicalExcursionStoppedPoissonLawV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast)

end Kyprianou.Ch06.Bridges


-- Prove2me | Definitions.hex_b5.hex_9c.Def_Kyprianou_Ch07_certificate_exercise_7_1_v2
-- name    : Kyprianou_Ch07_certificate_exercise_7_1_v2
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-04T05:43:00.76972+00:00
-- url     : https://prove2.me/theorems/b59c7cec-acb4-5743-83f1-b28af65f833e
-- title:
--   Full quantified certificate for exercise7_1SupremumMomentsAllPartsV2
-- statement:
--   The full quantified proposition of corrected Exercise 7.1, explicitly requiring almost-everywhere measurable exponential clocks at positive rates. All other hypotheses and three conclusions are unchanged.
-- source:
--   Kyprianou (2006), Exercise 7.1(i)–(iii) and (7.31), printed pp.206–207, original PDF pp.215–216, Windows Ky.pdf sheet 108.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch07

/-- Source-quantified full proposition of exercise7_1SupremumMomentsAllPartsV2. -/
def certificate_exercise_7_1_v2 : Prop :=
  ∀ {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (XK : Real → NNReal → Omega → Real)
    (e : Real → Omega → NNReal)
    (Pi : Measure Real) (b : Real) (sigma2 : NNReal)
    (PiK : Real → Measure Real) (bK : Real → Real)
    (FK : Real → NNReal → MeasurableSpace Omega)
    (Ldown : Real → NNReal → Omega → NNReal)
    (n : Nat) (hn : 1 ≤ n)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hMoment : (∫⁻ x : Real in Set.Ioi 1,
       ENNReal.ofReal (x ^ n) ∂Pi) < ⊤)
    (hPiK : ∀ K : Real, 0 < K → ∀ B : Set Real, MeasurableSet B →
       PiK K B =
          Pi (B ∩ Set.Ioi (-K)) +
          (if -K ∈ B then Pi (Set.Iic (-K)) else 0))
    (hXK : ∀ K : Real, 0 < K →
       Kyprianou.Ch06.IsRealLevyProcess P (XK K) ∧
       Kyprianou.Ch06.IsLevyKhintchineTriplet
         P (XK K) (bK K) sigma2 (PiK K))
    (hDescLocal : ∀ K : Real, 0 < K →
       Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
         P (FK K) (fun t omega => -XK K t omega) (Ldown K))
    (hEMeas : ∀ q : Real, 0 < q → AEMeasurable (e q) P)
    (hE : ∀ q : Real, 0 < q →
       (∀ t : NNReal, P {omega | t < e q omega} =
         ENNReal.ofReal (Real.exp (-q * (t : Real)))) ∧
       (∀ (m : Nat) (times : Fin m → NNReal)
         (A : Fin m → Set Real) (B : Set NNReal),
         (∀ i, MeasurableSet (A i)) → MeasurableSet B →
         P {omega | e q omega ∈ B ∧
           (∀ i : Fin m, X (times i) omega ∈ A i)} =
         P {omega | e q omega ∈ B} *
         P {omega | ∀ i : Fin m, X (times i) omega ∈ A i})),
    ((∀ K : Real, 0 < K →
       (∀ t : NNReal, 0 < t →
         Integrable (fun omega => (XK K t omega) ^ n) P) ∧
       (∀ t : NNReal, 0 < t → ∀ k : Nat,
         Integrable (fun omega =>
           let tau := Kyprianou.Ch06.inverseLocalTime (Ldown K) t omega
           if tau = ⊤ then (0 : Real)
           else (Kyprianou.Ch06.runningMaximum
             (fun s w => -XK K s w) (tau.untopD 0) omega) ^ k) P)) ∧
     (∀ q : Real, 0 < q →
       Integrable (fun omega =>
         (Kyprianou.Ch06.runningMaximum X (e q omega) omega) ^ n) P) ∧
     ((∀ k : Nat, 2 ≤ k →
         (∫⁻ x : Real in Set.Ioi 1,
           ENNReal.ofReal (x ^ k) ∂Pi) < ⊤) →
       (∀ᵐ omega ∂P,
          ∃ M : Real, ∀ t : NNReal, X t omega ≤ M) →
       ∀ k : Nat, 2 ≤ k →
         Integrable (fun omega =>
           (sSup {y : Real | ∃ t : NNReal, y = X t omega}) ^ (k - 1)) P))

end Kyprianou.Ch07



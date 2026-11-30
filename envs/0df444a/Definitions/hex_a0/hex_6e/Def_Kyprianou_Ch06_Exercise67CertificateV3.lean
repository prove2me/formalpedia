-- Prove2me | Definitions.hex_a0.hex_6e.Def_Kyprianou_Ch06_Exercise67CertificateV3
-- name    : Kyprianou_Ch06_Exercise67CertificateV3
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T20:37:13.632246+00:00
-- url     : https://prove2.me/theorems/a06e0a37-b1f5-566d-b82b-79e4eb158def
-- title:
--   Exercise 6.7 (corrected): second Wiener–Hopf identities (measurability correction) certificate
-- statement:
--   Part (i) holds for every real Lévy process at independent exponential times. Part (ii) requires a non-subordinator and an admissible local-time ladder exponent, with the removable diagonal included. All sampled random variables and the stated process coordinates are measurable; the killing and walk conventions are preserved.
-- source:
--   Kyprianou (2006), Exercise 6.7, printed p. 176, parts (i) and (ii).

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

def certificate_exercise_6_7_v3 : Prop := ∀
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (expTime : Real → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hExpTimeMeas : ∀ alpha : Real, 0 < alpha → Measurable (expTime alpha))
    (hExpTime : ∀ (alpha : Real), 0 < alpha →
      ∀ t : NNReal,
        P {omega | t < expTime alpha omega} =
          ENNReal.ofReal (Real.exp (-alpha * (t : Real))))
    (hExpIndependent : ∀ alpha : Real, 0 < alpha →
      ∀ (m : Nat) (times : Fin m → NNReal)
        (A : Fin m → Set Real) (B : Set NNReal),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        P {omega | expTime alpha omega ∈ B ∧
          (∀ i : Fin m, X (times i) omega ∈ A i)} =
            P {omega | expTime alpha omega ∈ B} *
            P {omega |
              ∀ i : Fin m, X (times i) omega ∈ A i}),
    (∀ (alpha beta x : Real), 0 < alpha → 0 ≤ beta →
      AEMeasurable (fun omega => runningMaximum X (expTime alpha omega) omega) P ∧
      AEMeasurable (firstEntranceTime X 0 (Set.Ioi x)) P ∧
      0 < (∫ omega, Real.exp (-beta *
        runningMaximum X (expTime alpha omega) omega) ∂P)) ∧
    (∀ (alpha beta x : Real), 0 < alpha → 0 ≤ beta →
      (∫ omega,
        let tau := firstEntranceTime X 0 (Set.Ioi x) omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-alpha * (↑(tau.untopD 0) : Real) -
          beta * X (tau.untopD 0) omega) ∂P) =
      (∫ omega,
        if x < runningMaximum X (expTime alpha omega) omega
        then Real.exp (-beta *
          runningMaximum X (expTime alpha omega) omega)
        else (0 : Real) ∂P) /
      (∫ omega,
        Real.exp (-beta *
          runningMaximum X (expTime alpha omega) omega) ∂P)) ∧
    (¬ IsSubordinatorProcess P X →
      ∀ (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
        (kappa : Real → Real → Real),
        IsAdmissibleLocalTimeAtMaximum P F X L →
        (∀ (alpha beta : Real), 0 ≤ alpha → 0 ≤ beta →
      ∀ t : NNReal,
        (∫ omega,
          let tau := inverseLocalTime L t omega
          if tau = ⊤ then (0 : Real)
          else Real.exp (-alpha * (↑(tau.untopD 0) : Real) -
            beta * runningMaximum X (tau.untopD 0) omega) ∂P) =
        Real.exp (-(t : Real) * kappa alpha beta)) →
      (∀ (alpha beta q : Real),
      0 < alpha → 0 ≤ beta → 0 < q →
      kappa alpha q ≠ 0 ∧
      (q = beta →
        DifferentiableAt Real (fun u => kappa alpha u) beta) ∧
      (∫ x in Set.Ioi (0 : Real),
        Real.exp (-q * x) *
          (∫ omega,
            let tau := firstEntranceTime X 0 (Set.Ioi x) omega
            if tau = ⊤ then (0 : Real)
            else Real.exp (-alpha * (↑(tau.untopD 0) : Real) -
              beta * (X (tau.untopD 0) omega - x)) ∂P) ∂volume) =
      (if q = beta then
        deriv (fun u => kappa alpha u) beta /
          kappa alpha beta
      else
        (kappa alpha q - kappa alpha beta) /
          ((q - beta) * kappa alpha q))))

end Kyprianou.Ch06



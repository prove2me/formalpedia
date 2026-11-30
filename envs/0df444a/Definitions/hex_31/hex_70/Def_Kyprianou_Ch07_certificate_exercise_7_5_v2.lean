-- Prove2me | Definitions.hex_31.hex_70.Def_Kyprianou_Ch07_certificate_exercise_7_5_v2
-- name    : Kyprianou_Ch07_certificate_exercise_7_5_v2
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-29T18:50:35.192468+00:00
-- url     : https://prove2.me/theorems/3170086c-2b67-5229-97de-51c4a762fb82
-- title:
--   Exercise 7.5: both ascending bivariate ladder jump formulae (left-limit correction) certificate
-- statement:
--   Exercise 7.5 with the genuine bivariate ascending ladder jump measure: the height jump uses the left limit of the ladder height in ladder time, rather than evaluation of the chronological running maximum at the left inverse time. Both original positive-height measure identities are retained, including jumps with zero chronological increment. In the spectrally positive specialisation the descending height is unit normalised.
-- source:
--   Kyprianou (2006), Exercise 7.5, p. 208 and solution pp. 339–340.

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch07

def certificate_exercise_7_5_v2 : Prop := ∀
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi : Measure Real)
    (PiAsc Uhat : Measure (NNReal × Real))
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hNotSubordinator : ¬ Kyprianou.Ch06.IsSubordinatorProcess P X)
    (hXTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F (fun t omega => -X t omega) Ldown)
    (hWienerHopfScale :
      Real.log
        (∫ omega,
          let tau := Kyprianou.Ch06.inverseLocalTime Lup 1 omega
          if tau = ⊤ then (0 : Real)
          else Real.exp (-((tau.untopD (0 : NNReal) : NNReal) : Real)) ∂P) *
      Real.log
        (∫ omega,
          let tau := Kyprianou.Ch06.inverseLocalTime Ldown 1 omega
          if tau = ⊤ then (0 : Real)
          else Real.exp (-((tau.untopD (0 : NNReal) : NNReal) : Real)) ∂P) = 1)
    (hSpectralPositiveUnitDescendingHeight :
      Pi (Set.Iio 0) = 0 →
      ∀ᵐ omega ∂P, ∀ s : NNReal,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown s omega
        tau ≠ ⊤ → 0 < tau.untopD 0 →
          Kyprianou.Ch06.runningMaximum
            (fun t w => -X t w) (tau.untopD 0) omega = (s : Real))
    (hAscJumpMeasure : ∀ B : Set (NNReal × Real),
      MeasurableSet B → (0 : NNReal × Real) ∉ B →
      Tendsto (fun h : Real =>
        ENNReal.ofReal (1 / h) *
          (∫⁻ omega,
            (∑' s : NNReal,
              if 0 < s ∧ s ≤ Real.toNNReal h then
                let tau := Kyprianou.Ch06.inverseLocalTime Lup s omega
                let tauLeft :=
                  Kyprianou.Ch06.inverseLocalTimeLeft Lup s omega
                if tau ≠ ⊤ ∧ tauLeft ≠ ⊤ ∧
                    ((tau.untopD 0 - tauLeft.untopD 0),
                     Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega -
                     sSup {a : Real | ∃ r : NNReal, r < s ∧
                       (Kyprianou.Ch06.inverseLocalTime Lup r omega) ≠ ⊤ ∧
                       a = Kyprianou.Ch06.runningMaximum X
                         ((Kyprianou.Ch06.inverseLocalTime Lup r omega).untopD 0) omega})
                      ∈ B
                then (1 : ENNReal) else 0
              else 0) ∂P))
        (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds (PiAsc B)))
    (hUhat : ∀ B : Set (NNReal × Real), MeasurableSet B →
      Uhat B =
        ∫⁻ s : Real in Set.Ici 0,
          P {omega | let tau :=
            Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal s) omega
            tau ≠ ⊤ ∧
            ((tau.untopD 0),
             Kyprianou.Ch06.runningMaximum
                (fun t omega => -X t omega) (tau.untopD 0) omega) ∈ B}
          ∂volume),
    ((∀ (At : Set NNReal) (Ah : Set Real),
      MeasurableSet At → MeasurableSet Ah →
      (∀ h : Real, h ∈ Ah → 0 < h) →
      PiAsc {zh | zh.1 ∈ At ∧ zh.2 ∈ Ah} =
        ∫⁻ zt : NNReal × Real in {zt | zt.1 ∈ At ∧ 0 ≤ zt.2},
          Pi {z : Real | z - zt.2 ∈ Ah} ∂Uhat) ∧
     (Pi (Set.Iio 0) = 0 →
       ∀ (At : Set NNReal) (Ah : Set Real),
       MeasurableSet At → MeasurableSet Ah →
       (∀ h : Real, h ∈ Ah → 0 < h) →
       PiAsc {zh | zh.1 ∈ At ∧ zh.2 ∈ Ah} =
         ∫⁻ theta : Real in Set.Ici 0,
           P {omega | let tau :=
             (Kyprianou.Ch06.inverseLocalTime Ldown
               (Real.toNNReal theta) omega)
             tau ≠ ⊤ ∧ (tau.untopD 0) ∈ At} *
           Pi {z : Real | z - theta ∈ Ah} ∂volume))

end Kyprianou.Ch07



-- Prove2me | Definitions.hex_4c.hex_c9.Def_Kyprianou_Ch07_certificate_exercise_7_5_v3
-- name    : Kyprianou_Ch07_certificate_exercise_7_5_v3
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-29T19:02:13.133814+00:00
-- url     : https://prove2.me/theorems/4cc9822e-2b32-4d17-8a92-c28dd2e4cc0c
-- title:
--   Exercise 7.5: bivariate ladder jump measure including subordinators certificate
-- statement:
--   Exercise 7.5: general bivariate ladder jump measure identity on positive height for all non-compound-Poisson Levy processes, including subordinators. The spectrally positive formula additionally requires the surviving descending height to equal its ladder parameter, including at chronological time zero. This normalisation belongs only to the specialised formula; a subordinator has zero descending height and cannot admit that normalisation.
-- source:
--   Kyprianou (2006), Exercise 7.5 p. 208 and solution pp. 339–340; source boundary and descending-height normalisation clarified.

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

def certificate_exercise_7_5_v3 : Prop := ∀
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
       (∀ᵐ omega ∂P, ∀ s : NNReal,
         let tau := Kyprianou.Ch06.inverseLocalTime Ldown s omega
         tau ≠ ⊤ →
           Kyprianou.Ch06.runningMaximum
             (fun t w => -X t w) (tau.untopD 0) omega = (s : Real)) →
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



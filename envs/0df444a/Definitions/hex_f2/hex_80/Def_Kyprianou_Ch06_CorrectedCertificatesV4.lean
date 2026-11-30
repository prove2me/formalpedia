-- Prove2me | Definitions.hex_f2.hex_80.Def_Kyprianou_Ch06_CorrectedCertificatesV4
-- name    : Kyprianou_Ch06_CorrectedCertificatesV4
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T10:03:44.614183+00:00
-- url     : https://prove2.me/theorems/f280cd19-4881-459d-8338-b200bffeb8c9
-- title:
--   Chapter 6 corrected Lemma 6.9 and Exercise 6.5 certificates
-- statement:
--   Exact quantified copies of the corrected completeness-aware Lemma 6.9 and admissible complex descending ladder-height transform Exercise 6.5.
-- source:
--   Kyprianou (2006), Chapter 6, pp. 148 and 175–176.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
namespace Kyprianou.Ch06
def certificate_result_6_9_v2 : Prop := ∀
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hC : ∀ t (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A),
    ∀ s : NNReal,
      IsStopTime F (fun w => inverseLocalTime L s w) ∧
      IsStopTime F (fun w => inverseLocalTimeLeft L s w)

def certificate_exercise_6_5_v3 : Prop := ∀
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Ldown : NNReal → Omega → NNReal)
    (b mu : Real) (sigma2 : NNReal) (nu : Measure Real)
    (nuDesc : Measure NNReal)
    (driftDesc killDesc : NNReal)
    (hatKappa : Complex → Complex)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hMean : Integrable (X 1) P ∧
      (∫ omega, X 1 omega ∂P) = mu ∧ 0 < mu)
    (hDescLocal : IsAdmissibleLocalTimeAtMaximum P F
      (fun t omega => -X t omega) Ldown)
    (hDescMeasure : nuDesc {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nuDesc) < ⊤)
    (hDescLaw : ∀ (t : NNReal) (beta : Complex), 0 ≤ beta.re →
      (∫ omega,
        let tau := inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (-beta *
          (↑(runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * hatKappa beta))
    (hHatTriplet : ∀ beta : NNReal,
      hatKappa (↑(beta : Real) : Complex) =
        (↑((killDesc : Real) +
          (driftDesc : Real) * (beta : Real)) : Complex) +
        ↑((∫⁻ y : NNReal,
          ENNReal.ofReal
            (1 - Real.exp (-(beta : Real) * (y : Real)))
          ∂nuDesc).toReal)),
    -- (i) Integrated negative-tail mass is finite
    ((∫⁻ x in Set.Iio (-1 : Real),
      nu (Set.Iio x) ∂volume) < ⊤) ∧
    -- (ii) Descending Fourier exponent, with its source sign convention
    (∃ c : Real, 0 < c ∧
      (∀ theta : Real,
        hatKappa (Complex.I * (↑theta : Complex)) =
          (↑c : Complex) *
            ((↑mu : Complex) +
              Complex.I * (↑(theta * (sigma2 : Real) / 2) : Complex) +
              ∫ x in Set.Iio (0 : Real),
                (1 - Complex.exp (Complex.I *
                   (↑(theta * x) : Complex))) *
                (↑((nu (Set.Iio x)).toReal) : Complex) ∂volume)) ∧
      -- A positive deterministic rescaling of local time makes the
      -- descending height jump law nu(-infinity,-y)dy and drift sigma2/2
      -- with killing rate mu
      (∀ A : Set NNReal, MeasurableSet A →
        nuDesc A =
          ENNReal.ofReal c *
            (∫⁻ y in A ∩ Set.Ioi (0 : NNReal),
              nu (Set.Iio (-(y : Real))) ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))))) ∧
      (driftDesc : Real) = c * ((sigma2 : Real) / 2) ∧
      (killDesc : Real) = c * mu)
end Kyprianou.Ch06



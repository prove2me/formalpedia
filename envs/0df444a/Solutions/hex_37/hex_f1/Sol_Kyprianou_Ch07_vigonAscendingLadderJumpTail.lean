-- Prove2me | solution 1 for Kyprianou.Ch07.vigonAscendingLadderJumpTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:37:59.41039+00:00
-- url     : https://prove2.me/submissions/fab766b3-b796-4317-a663-09e3a88b4c20

import Theorems.hex_2a.hex_77.Thm_vigonTailFromCommonRenewalOvershootKernelV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_8c.hex_0e.Thm_vigonOriginalPositiveOvershootRenewalKernelV1
import Theorems.hex_8c.hex_b8.Thm_vigonActualAscendingRenewalHasFinitePositiveInitialBandsV1
import Theorems.hex_0a.hex_ef.Thm_vigonOriginalPositiveOvershootHasAscendingJumpRenewalKernelV1
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi PiH Uhat : Measure Real)
    (etaUp driftUp : Real) (phiUp : Real → Real)
    (Psi : Real → Complex)
    (kappaUp kappaDown : Complex → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hXTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet
      P X b sigma2 Pi)
    (hLocalUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F X Lup)
    (hLocalDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F (fun t omega => -X t omega) Ldown)
    (hHTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet
      etaUp driftUp PiH phiUp)
    (hAscendingLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega) ∂P) =
      Real.exp (-(t : Real) * phiUp theta))
    (hAscendingExponent : ∀ theta : Real, 0 ≤ theta →
      kappaUp (theta : Complex) = (phiUp theta : Complex))
    (hDescendingLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) ∂P) =
      Real.exp (-(t : Real) *
        (kappaDown (theta : Complex)).re))
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta))
    (hUpCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (Complex.I * (theta : Complex) *
            (↑(Kyprianou.Ch06.runningMaximum X
              (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaUp (-(Complex.I * (theta : Complex)))))
    (hDownCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (-(Complex.I * (theta : Complex)) *
            (↑(Kyprianou.Ch06.runningMaximum
              (fun s w => -X s w) (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaDown (Complex.I * (theta : Complex))))
    (hWienerHopfNormalization : ∀ theta : Real,
      kappaUp (-(Complex.I * (theta : Complex))) *
        kappaDown (Complex.I * (theta : Complex)) = Psi theta)
    (hDescendingPotential : ∀ B : Set Real, MeasurableSet B →
      Uhat B =
        ∫⁻ t : Real in Set.Ici 0,
          P {omega | let tau :=
              Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal t) omega
            tau ≠ ⊤ ∧
              Kyprianou.Ch06.runningMaximum
                (fun s w => -X s w) (tau.untopD 0) omega ∈ B}
          ∂volume) :
    ∀ y : Real, 0 < y →
      PiH (Set.Ioi y) =
        ∫⁻ z : Real in Set.Ici 0,
          Pi (Set.Ioi (y + z)) ∂Uhat := by
  obtain ⟨U,hU,hOrigin⟩ := vigonOriginalPositiveOvershootRenewalKernelV1 P X F Lup Ldown b sigma2
    Pi Uhat Psi kappaUp kappaDown hX hNonCompound hXTriplet hLocalUp hLocalDown
    hPsi hUpCharacteristic hDownCharacteristic hWienerHopfNormalization hDescendingPotential
  have hMass := vigonActualAscendingRenewalHasFinitePositiveInitialBandsV1 P X F Lup Ldown b sigma2 Pi PiH Uhat etaUp driftUp phiUp Psi kappaUp kappaDown hX hNonCompound hXTriplet hLocalUp hLocalDown hHTriplet hAscendingLaw hAscendingExponent hDescendingLaw hPsi hUpCharacteristic hDownCharacteristic hWienerHopfNormalization hDescendingPotential U hU
  have hOwn := vigonOriginalPositiveOvershootHasAscendingJumpRenewalKernelV1 P X F Lup Ldown b sigma2 Pi PiH Uhat etaUp driftUp phiUp Psi kappaUp kappaDown hX hNonCompound hXTriplet hLocalUp hLocalDown hHTriplet hAscendingLaw hAscendingExponent hDescendingLaw hPsi hUpCharacteristic hDownCharacteristic hWienerHopfNormalization hDescendingPotential U hU
  exact vigonTailFromCommonRenewalOvershootKernelV1 U Uhat Pi PiH hMass
    (fun x y hx hy => (hOwn x y hx hy).symm.trans (hOrigin x y hx hy))


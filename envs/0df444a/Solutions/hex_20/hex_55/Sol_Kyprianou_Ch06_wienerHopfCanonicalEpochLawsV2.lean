-- Prove2me | solution 1 for Kyprianou.Ch06.wienerHopfCanonicalEpochLawsV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:03:18.483136+00:00
-- url     : https://prove2.me/submissions/f27ee21c-97a5-4832-9c78-2f9aa8f460a0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_02.hex_86.Thm_Kyprianou_Ch06_wienerHopfCanonicalEpochPairMeasurabilityV2
import Theorems.hex_f5.hex_ab.Thm_Kyprianou_Ch06_wienerHopfCanonicalEpochContactV2
import Theorems.hex_cd.hex_f2.Thm_Kyprianou_Ch06_wienerHopfCanonicalEpochReversalV2
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib.Analysis.Calculus.FDeriv.Defs
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

/-- Canonical extrema epochs, measurability and reversal law. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (e : Omega → NNReal) (p : Real)
    (psi : Real → Complex)
    (kappa kappaHat : Complex → Complex → Complex)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown :
      IsAdmissibleLocalTimeAtMaximum P F
        (fun t omega => -X t omega) Ldown)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hExpIndependent : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {omega | e omega ∈ B ∧
        (∀ i : Fin m, X (times i) omega ∈ A i)} =
        P {omega | e omega ∈ B} *
        P {omega | ∀ i : Fin m, X (times i) omega ∈ A i})
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(theta * X t omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (hKappa : ∀ (alpha beta : Complex),
      0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ omega,
        let tau := inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (
          -alpha * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
          beta * (↑(runningMaximum X (tau.untopD 0) omega) : Complex))
          ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * kappa alpha beta))
    (hKappaHat : ∀ (alpha beta : Complex),
      0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ omega,
        let tau := inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (
          -alpha * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
          beta * (↑(runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) : Complex))
          ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * kappaHat alpha beta))
    (hKappaHolomorphic : ∀ alpha : Complex, 0 < alpha.re →
      DifferentiableOn Complex (fun beta => kappa alpha beta)
        {beta : Complex | 0 < beta.re})
    (hKappaHatHolomorphic : ∀ alpha : Complex, 0 < alpha.re →
      DifferentiableOn Complex (fun beta => kappaHat alpha beta)
        {beta : Complex | 0 < beta.re})
    (hKappaContinuous : ContinuousOn
      (fun ab : Complex × Complex => kappa ab.1 ab.2)
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hKappaHatContinuous : ContinuousOn
      (fun ab : Complex × Complex => kappaHat ab.1 ab.2)
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re}) :
    let high : Omega → Real := fun omega =>
      runningMaximum X (e omega) omega
    let low : Omega → Real := fun omega =>
      -runningMaximum (fun t w => -X t w) (e omega) omega
    -- The compact completed graph admits an extremum even at a left limit.
    let G : Omega → NNReal := fun omega =>
      sSup {r : NNReal | r ≤ e omega ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e omega ∧
          |(u : Real) - (r : Real)| < eps ∧ high omega - eps < X u omega}
    let D : Omega → NNReal := fun omega =>
      sSup {r : NNReal | r ≤ e omega ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e omega ∧
          |(u : Real) - (r : Real)| < eps ∧ X u omega < low omega + eps}
    let positivePair : Omega → NNReal × Real := fun omega =>
      (G omega, high omega)
    let negativePair : Omega → NNReal × Real := fun omega =>
      (e omega - G omega, X (e omega) omega - high omega)
    let muPlus : Measure (NNReal × Real) :=
      Measure.map positivePair P
    let muMinus : Measure (NNReal × Real) :=
      Measure.map negativePair P
    AEMeasurable positivePair P ∧ AEMeasurable negativePair P ∧
    AEMeasurable (fun omega => (D omega, low omega)) P ∧
    (∀ᵐ omega ∂P,
      G omega ≤ e omega ∧ D omega ≤ e omega ∧
      G omega = lastEpochAtRunningMaximum X (e omega) omega ∧
      D omega = lastEpochAtRunningMinimum X (e omega) omega) ∧
    Measure.map negativePair P =
      Measure.map (fun omega => (D omega, low omega)) P := by
  dsimp only
  have hm := wienerHopfCanonicalEpochPairMeasurabilityV2 P X F Lup Ldown e p psi kappa kappaHat hp hX hNonCompound hLup hLdown hExpMeas hExp hExpIndependent hPsi hKappa hKappaHat hKappaHolomorphic hKappaHatHolomorphic hKappaContinuous hKappaHatContinuous
  have hc := wienerHopfCanonicalEpochContactV2 P X F Lup Ldown e p psi kappa kappaHat hp hX hNonCompound hLup hLdown hExpMeas hExp hExpIndependent hPsi hKappa hKappaHat hKappaHolomorphic hKappaHatHolomorphic hKappaContinuous hKappaHatContinuous
  have hr := wienerHopfCanonicalEpochReversalV2 P X F Lup Ldown e p psi kappa kappaHat hp hX hNonCompound hLup hLdown hExpMeas hExp hExpIndependent hPsi hKappa hKappaHat hKappaHolomorphic hKappaHatHolomorphic hKappaContinuous hKappaHatContinuous
  exact ⟨hm.1, hm.2.1, hm.2.2, hc, hr⟩

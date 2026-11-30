-- Prove2me | Definitions.hex_ea.hex_26.Def_Kyprianou_Ch05_ChapterCertificateCorrectionsV2
-- name    : Kyprianou_Ch05_ChapterCertificateCorrectionsV2
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-27T13:16:10.51875+00:00
-- url     : https://prove2.me/theorems/ea2663f1-3f8e-5de7-aa23-cf318b7d893c
-- title:
--   Chapter 5: corrected certificates for Theorem 5.14, Corollary 5.15 and Exercises 5.2 and 5.4
-- statement:
--   Universally quantified propositions exactly matching the four corrected milestone statements. These are propositions, not proof assumptions. They preserve the valid portions of the chapter and replace the documented defective formulations.
-- source:
--   Kyprianou (2006), Chapter 5, pp. 127–135 and 322–324; combined audit dated 27 November 2026.

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_fb.hex_2b.Def_Kyprianou_Ch03_IsSubordinator
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Mathlib
import Mathlib.MeasureTheory.Group.Convolution

open MeasureTheory Filter ProbabilityTheory

open scoped NNReal ENNReal

set_option autoImplicit false

namespace Kyprianou.Ch05

/-- Exact corrected quantified proposition for karamataMonotoneDensityInfinityV2. -/
noncomputable def certificate_5_14V2 : Prop :=
  ∀ (U : Measure Real) (u L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtInfinity L)
    (hRho : 0 < rho)
    (hDensity : U =
      ((volume : Measure Real).restrict (Set.Ici 0)).withDensity
        (fun x : Real => ENNReal.ofReal (u x)))
    (hNonnegative : ∀ x : Real, 0 ≤ x → 0 ≤ u x)
    (hMeasurable : Measurable u)
    (hLocallyFinite : ∀ a : Real, U (Set.Icc 0 a) < ⊤)
    (hEventuallyMonotone : UltimatelyMonotone u),
    (Tendsto
       (fun theta : Real =>
         (positiveLaplace U theta).toReal /
           (theta ^ (-rho) * L (1 / theta)))
       (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1)) ↔
    (Tendsto
       (fun x : Real =>
         u x / (x ^ (rho - 1) * L x / Real.Gamma rho))
       atTop (nhds 1))


/-- Exact corrected quantified proposition for karamataTauberianZeroV2. -/
noncomputable def certificate_5_15V2 : Prop :=
  ∀ (U : Measure Real) (L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtZero L)
    (hRho : 0 ≤ rho)
    (hSupport : U (Set.Iio (0 : Real)) = 0)
    (hFiniteLaplace : ∃ s : Real, 0 < s ∧ positiveLaplace U s < ⊤),
    ((Tendsto
        (fun theta : Real =>
          (positiveLaplace U theta).toReal /
            (theta ^ (-rho) * L (1 / theta)))
        atTop (nhds 1)) ↔
     (Tendsto
        (fun x : Real =>
          (cumulativePotential U x).toReal /
            (x ^ rho * L x / Real.Gamma (1 + rho)))
        (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1))) ∧
    (0 < rho →
      ∀ (u : Real → Real),
        U = ((volume : Measure Real).restrict (Set.Ici 0)).withDensity
          (fun x : Real => ENNReal.ofReal (u x)) →
        Measurable u →
        (∀ x : Real, 0 ≤ x → 0 ≤ u x) →
        UltimatelyMonotoneAtZero u →
        ((Tendsto
           (fun theta : Real =>
             (positiveLaplace U theta).toReal /
               (theta ^ (-rho) * L (1 / theta)))
           atTop (nhds 1)) ↔
         (Tendsto
           (fun x : Real =>
             u x / (x ^ (rho - 1) * L x / Real.Gamma rho))
           (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1))))


/-- Exact corrected quantified proposition for exercise52SpectrallyPositiveRiskJointLawV2. -/
noncomputable def certificate_exercise_5_2V2 : Prop :=
  ∀ {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y X Xleft : NNReal → Omega → Real)
    (triplet : ProbabilityTheory.LevyKhintchineTriple)
    (hLevy : ProbabilityTheory.IsLevyProcess Y P)
    (hLK : ∀ (t : NNReal) (xi : Real),
      charFun (P.map (Y t)) xi =
        Complex.exp (((t : Real) : Complex) *
          Kyprianou.Ch01.levyTripleExponent triplet xi))
    (hBV : triplet.gaussianVariance = 0 ∧
       (∫⁻ z in Set.Ioo (-1 : Real) 1,
         ENNReal.ofReal |z| ∂triplet.levyMeasure) < ⊤)
    (hPositiveJumps : triplet.levyMeasure (Set.Iio 0) = 0)
    (hDownwardDrift : ∀ᵐ omega : Omega ∂P,
      Tendsto (fun t : NNReal => Y t omega) atTop atBot)
    (m : Real)
    (hM : m =
       ∫ z in Set.Ioi (0 : Real),
         (triplet.levyMeasure (Set.Ioi z)).toReal ∂volume)
    (hMPositive : 0 < m)
    (hMFinite : IntegrableOn
      (fun z : Real => (triplet.levyMeasure (Set.Ioi z)).toReal)
      (Set.Ioi 0) volume)
    (d : Real)
    (hDrift : d = -(triplet.drift -
      ∫ z in Set.Ioo (-1 : Real) 1, z ∂triplet.levyMeasure))
    (hNetProfit : m < d)
    (F : Measure Real)
    (hJumpLaw : F = ascendingRecordJumpDistribution
      triplet.levyMeasure m)
    (deathX : Omega → WithTop NNReal)
    (hX : IsKilledSubordinator P X deathX 0)
    (hXCompoundPoisson : ∀ (t : NNReal) (theta : Real),
        0 ≤ theta →
          (∫ omega, Real.exp (-theta*X t omega) ∂P) =
            Real.exp (-(t : Real) *
              (∫ z in Set.Ioi 0,
                (1-Real.exp (-theta*z)) ∂F)))
    (hLeftX : IsLeftLimitVersion P X Xleft),
    let r := m / d
    let convPow : Nat → Measure Real :=
      Nat.rec (Measure.dirac (0 : Real)) (fun _ mu => mu.conv F)
    let kernel : Real → Set Real → Set Real → Real :=
      fun x A B => r * ∑' n : Nat, r ^ n *
        (∫⁻ z in Set.Icc (0 : Real) x,
          ∫⁻ j in Set.Ioi (x-z),
            (Set.indicator {j : Real | z+j-x ∈ A ∧ x-z ∈ B}
              (fun _ : Real => (1 : ENNReal)) j)
              ∂F ∂(convPow n)).toReal
    (∀ x : Real, 0 < x →
      0 < (P {omega : Omega |
        PassageFinite Y (fun _ => (⊤ : WithTop NNReal)) x omega}).toReal ∧
      (P {omega : Omega | PassageFinite X deathX x omega}).toReal = 1 ∧
      (P {omega : Omega |
        PassageFinite Y (fun _ => (⊤ : WithTop NNReal)) x omega}).toReal =
          kernel x Set.univ Set.univ ∧
      (∀ A B : Set Real, MeasurableSet A → MeasurableSet B →
        (P {omega : Omega |
           PassageFinite Y (fun _ => (⊤ : WithTop NNReal)) x omega ∧
           passageOvershoot Y (fun _ => (⊤ : WithTop NNReal)) x omega ∈ A ∧
           x - runningSupremumBefore Y
             (passageFiniteTime Y
               (fun _ => (⊤ : WithTop NNReal)) x omega) omega ∈ B}).toReal =
          kernel x A B ∧
        conditionalRunningSupremumPair P Y
          (fun _ => (⊤ : WithTop NNReal)) x A B =
          kernel x A B / kernel x Set.univ Set.univ)) ∧
    ((IntegrableOn
       (fun z : Real => z * (triplet.levyMeasure (Set.Ioi z)).toReal)
       (Set.Ioi 0) volume) →
    ∀ u y : Real, 0 < u → 0 < y →
      Tendsto
        (fun x : Real =>
          (P {omega : Omega |
          PassageFinite X deathX x omega ∧
          passageOvershoot X deathX x omega ∈ Set.Ioi u ∧
          passageUndershoot X Xleft deathX x omega ∈ Set.Ioi y}).toReal)
        atTop
        (nhds
          ((∫ z in Set.Ioi (u+y),
              (F (Set.Ioi z)).toReal ∂volume) /
                (∫ z : Real, z ∂F))))


/-- Exact corrected quantified proposition for exercise54CorrelatedBivariateQuadrupleLawV2. -/
noncomputable def certificate_exercise_5_4V2 : Prop :=
  ∀ {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Y Xleft Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta dX dY : Real)
    (Pi U : Measure (Real × Real))
    (hBivariate : IsKilledBivariateSubordinator P X Y death eta dX dY Pi)
    (hJointStationary : ∀ s t : NNReal,
      P.map (fun omega : Omega =>
        (X (s+t) omega - X s omega, Y (s+t) omega - Y s omega)) =
      P.map (fun omega : Omega => (X t omega, Y t omega)))
    (hJointIndependent : ∀ (n : Nat) (times : Fin (n+1) → NNReal),
      Monotone times →
      iIndepFun (fun i : Fin n => fun omega : Omega =>
        (X (times i.succ) omega - X (times i.castSucc) omega,
         Y (times i.succ) omega - Y (times i.castSucc) omega)) P)
    (hNoZeroMark : Pi {((0 : Real), (0 : Real))} = 0)
    (hPotential : IsBivariateKilledPotential P X Y death U)
    (hLeftX : IsLeftLimitVersion P X Xleft)
    (hLeftY : IsLeftLimitVersion P Y Yleft),
  ∀ x : Real, 0 < x →
    ∀ T S B A : Set Real,
      MeasurableSet T → MeasurableSet S →
      MeasurableSet B → MeasurableSet A →
      T ⊆ Set.Ici (0 : Real) → S ⊆ Set.Ici (0 : Real) →
      B ⊆ Set.Icc (0 : Real) x → A ⊆ Set.Ioi (0 : Real) →
      P {omega : Omega |
        PassageFinite Y death x omega ∧
        (X (passageFiniteTime Y death x omega) omega -
          Xleft (passageFiniteTime Y death x omega) omega) ∈ T ∧
        Xleft (passageFiniteTime Y death x omega) omega ∈ S ∧
        (x - Yleft (passageFiniteTime Y death x omega) omega) ∈ B ∧
        (Y (passageFiniteTime Y death x omega) omega-x) ∈ A} =
       bivariateQuadrupleKernel U Pi x T S B A


end Kyprianou.Ch05



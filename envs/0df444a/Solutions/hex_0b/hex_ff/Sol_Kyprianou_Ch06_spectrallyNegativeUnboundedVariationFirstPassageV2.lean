-- Prove2me | solution 1 for Kyprianou.Ch06.spectrallyNegativeUnboundedVariationFirstPassageV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:36:59.306084+00:00
-- url     : https://prove2.me/submissions/f149437f-4cac-440a-a66b-2309e1397caf

import Theorems.hex_d1.hex_62.Thm_Kyprianou_Ch06_snUBVLadderDriftAndActivity
import Theorems.hex_a2.hex_24.Thm_Kyprianou_Ch06_snUBVFirstPassagePathLimits
import Theorems.hex_63.hex_a5.Thm_Kyprianou_Ch06_snUBVLowerRegularityClockDecay
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (psi : NNReal → Real) (Phi : NNReal → NNReal)
    (kill drift : NNReal) (ladderJump : Measure NNReal)
    (e : Omega → NNReal) (q : Real)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hUnboundedVariation : ¬ (sigma2 = 0 ∧
      (∫⁻ y in {y : Real | |y| < 1},
        ENNReal.ofReal |y| ∂nu) < ⊤))
    (hLaplace : ∀ (t lambda : NNReal),
      (∫ omega,
        Real.exp ((lambda : Real) * X t omega) ∂P) =
          Real.exp ((t : Real) * psi lambda))
    (hRightInverse : ∀ a : NNReal,
      psi (Phi a) = (a : Real))
    (hLadderMeasure : ladderJump {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real))
        ∂ladderJump) < ⊤)
    (hLadderExponent : ∀ a : NNReal,
      (Phi a : Real) = (kill : Real) +
        (drift : Real) * (a : Real) +
        (∫⁻ y : NNReal,
          ENNReal.ofReal
            (1 - Real.exp (-(a : Real) * (y : Real)))
          ∂ladderJump).toReal)
    (hPassageTransform : ∀ (a x : NNReal),
      (∫ omega,
        if firstEntranceTime X 0 (Set.Ioi (x : Real)) omega = ⊤
        then (0 : Real)
        else Real.exp (-(a : Real) *
          (↑((firstEntranceTime X 0
             (Set.Ioi (x : Real)) omega).untopD 0) : Real)) ∂P) =
        Real.exp (-(x : Real) * (Phi a : Real)))
    (hq : 0 < q)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-q * (t : Real))))
    (hIndependent : ∀ (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {omega | e omega ∈ B ∧
        (∀ i : Fin k, X (times i) omega ∈ A i)} =
        P {omega | e omega ∈ B} *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    (drift = 0) ∧
    (∀ᵐ omega ∂P, ∃ delta : NNReal, 0 < delta ∧
      ∀ x : NNReal, 0 < x → x < delta →
        firstEntranceTime X 0 (Set.Ioi (x : Real)) omega ≠ ⊤) ∧
    (∀ᵐ omega ∂P,
      Tendsto (fun x : NNReal =>
        (firstEntranceTime X 0 (Set.Ioi (x : Real))
          omega).untopD 0 / x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (∀ᵐ omega ∂P,
      ∀ M : Real, ∀ delta : NNReal, 0 < delta →
        ∃ t : NNReal, 0 < t ∧ t < delta ∧
          M < X t omega / (t : Real)) ∧
    IsRegularFor P X 0 (Set.Ioi 0) ∧
    ladderJump (Set.Ioi 0) = ⊤ ∧
    IsRegularFor P X 0 (Set.Iio 0) ∧
    Tendsto (fun theta : Real =>
      ∫ omega,
        Real.exp (theta *
          sInf ((fun s : NNReal => X s omega) ''
            Set.Icc 0 (e omega))) ∂P)
      atTop (nhds 0) := by
  obtain ⟨hd,hj⟩ := snUBVLadderDriftAndActivity P X b sigma2 nu psi Phi kill drift ladderJump hX hTriplet hNoPositiveJumps hUnboundedVariation hLaplace hRightInverse hLadderMeasure hLadderExponent
  obtain ⟨hf,ht,hs,hr⟩ := snUBVFirstPassagePathLimits P X b sigma2 nu psi Phi kill drift ladderJump hX hTriplet hNoPositiveJumps hUnboundedVariation hLaplace hRightInverse hLadderMeasure hLadderExponent hPassageTransform hd
  obtain ⟨hl,he⟩ := snUBVLowerRegularityClockDecay P X b sigma2 nu psi Phi kill drift ladderJump e q hX hTriplet hNoPositiveJumps hUnboundedVariation hLaplace hRightInverse hLadderMeasure hLadderExponent hPassageTransform hq hExpMeas hExp hIndependent
  exact ⟨hd,hf,ht,hs,hr,hj,hl,he⟩

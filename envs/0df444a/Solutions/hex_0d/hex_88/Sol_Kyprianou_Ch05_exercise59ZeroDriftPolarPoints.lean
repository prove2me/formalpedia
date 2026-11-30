-- Prove2me | solution 1 for Kyprianou.Ch05.exercise59ZeroDriftPolarPoints
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:59:16.135938+00:00
-- url     : https://prove2.me/submissions/78d45423-ff55-4fe5-ae36-cb17945b1e55

import Mathlib
import Definitions.hex_fb.hex_2b.Def_Kyprianou_Ch03_IsSubordinator
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_69.hex_ed.Thm_Kyprianou_Ch05_levyBVInfiniteActivityAtomlessV1
import Theorems.hex_de.hex_bd.Thm_Kyprianou_Ch05_zeroDriftJumpRangeNullV1
import Theorems.hex_e4.hex_8a.Thm_Kyprianou_Ch05_levyNullRangeAtomlessPolarV1
import Theorems.hex_9b.hex_1b.Thm_Kyprianou_Ch05_zeroDriftJumpRepresentationV1
import Theorems.hex_fe.hex_5e.Thm_Kyprianou_Ch05_bvIndependentSubordinatorDecompositionV1
import Theorems.hex_75.hex_31.Thm_Kyprianou_Ch05_bvMinAbsIntegrableV1
import Theorems.hex_a5.hex_7c.Thm_Kyprianou_Ch02_levyBoundedVariationSufficiencyV1
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hLevy : ProbabilityTheory.IsLevyProcess X P)
    (triplet : ProbabilityTheory.LevyKhintchineTriple)
    (hTriplet : ∀ (t : NNReal) (xi : Real),
      charFun (P.map (X t)) xi =
        Complex.exp (((t : Real) : Complex) *
          Kyprianou.Ch01.levyTripleExponent triplet xi))
    (hBV : triplet.gaussianVariance = 0 ∧
       (∫⁻ z in Set.Ioo (-1 : Real) 1,
         ENNReal.ofReal |z| ∂triplet.levyMeasure) < ⊤)
    (hZeroDrift : triplet.drift -
       (∫ z in Set.Ioo (-1 : Real) 1, z ∂triplet.levyMeasure) = 0)
    (hNotCompoundPoisson : triplet.levyMeasure Set.univ = ⊤) :
  (∀ x : Real,
    P {omega : Omega |
      ∃ t : NNReal, 0 < t ∧ X t omega = x} = 0) ∧
  ∃ Xplus Xminus : NNReal → Omega → Real,
    Kyprianou.Ch03.IsSubordinator P Xplus ∧
    Kyprianou.Ch03.IsSubordinator P Xminus ∧
    (∀ᵐ omega : Omega ∂P, ∀ t : NNReal,
       X t omega = Xplus t omega - Xminus t omega) ∧
    Indep
      (MeasurableSpace.comap
        (fun omega : Omega => fun t : NNReal => Xplus t omega) inferInstance)
      (MeasurableSpace.comap
        (fun omega : Omega => fun t : NNReal => Xminus t omega) inferInstance)
      P := by
  have hrep := Kyprianou.Ch05.zeroDriftJumpRepresentationV1
    P X hLevy triplet hTriplet hBV hZeroDrift
  have hRange : ∀ᵐ ω ∂P, ∀ T : NNReal,
      volume (closure ((fun t => X t ω) '' Set.Icc 0 T)) = 0 := by
    filter_upwards [hrep] with ω hω
    exact Kyprianou.Ch05.zeroDriftJumpRangeNullV1 (fun t => X t ω) hω
  have hAtom := Kyprianou.Ch05.levyBVInfiniteActivityAtomlessV1
    P X hLevy triplet hTriplet hBV hNotCompoundPoisson
  refine ⟨Kyprianou.Ch05.levyNullRangeAtomlessPolarV1 P X hLevy hAtom hRange, ?_⟩
  apply Kyprianou.Ch05.bvIndependentSubordinatorDecompositionV1 P X hLevy
  rcases triplet with ⟨b, σ, ν, hν⟩
  rcases hBV with ⟨hσ, hs⟩
  change σ = 0 at hσ
  subst σ
  have hc : ∀ (t : NNReal) (ξ : Real),
      charFun (P.map (X t)) ξ =
        Complex.exp (((t : Real) : Complex) *
          Kyprianou.Ch01.levyTripleExponent
            ⟨-(-b), (0 : NNReal)^2, ν, hν⟩ ξ) := by
    intro t ξ
    simpa using hTriplet t ξ
  exact Kyprianou.Ch02.levyBoundedVariationSufficiencyV1
    (-b) 0 ν hν P X hLevy hc
    ⟨rfl, Kyprianou.Ch05.bvMinAbsIntegrableV1 ν hν hs⟩

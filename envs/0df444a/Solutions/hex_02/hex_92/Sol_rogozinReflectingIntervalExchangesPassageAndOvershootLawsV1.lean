-- Prove2me | solution 1 for rogozinReflectingIntervalExchangesPassageAndOvershootLawsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:18:37.977452+00:00
-- url     : https://prove2.me/submissions/55b823ba-092b-470d-be0b-0bc59cb87ddf

import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
open MeasureTheory Set Kyprianou.Ch07
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (x : ℝ) :
    let N := fun t w => -X t w
    (firstUpOfOne N (1-x) = firstDownOfZero X x) ∧
    (firstDownOfZero N (1-x) = firstUpOfOne X x) ∧
    (upperExitOvershootLaw P N (1-x) = lowerExitOvershootLaw P X x) ∧
    (lowerExitOvershootLaw P N (1-x) = upperExitOvershootLaw P X x) := by
  let N := fun t w => -X t w
  have hU : firstUpOfOne N (1-x) = firstDownOfZero X x := by
    funext w
    unfold firstUpOfOne firstDownOfZero
    apply congrArg (fun S : Set NNReal => sInf ((fun t : NNReal => (t : WithTop NNReal)) '' S))
    ext t
    change (0 < t ∧ 1 < (1-x)+ -X t w) ↔ (0 < t ∧ x+X t w < 0)
    constructor
    · rintro ⟨ht,h⟩; exact ⟨ht,by linarith⟩
    · rintro ⟨ht,h⟩; exact ⟨ht,by linarith⟩
  have hD : firstDownOfZero N (1-x) = firstUpOfOne X x := by
    funext w
    unfold firstUpOfOne firstDownOfZero
    apply congrArg (fun S : Set NNReal => sInf ((fun t : NNReal => (t : WithTop NNReal)) '' S))
    ext t
    change (0 < t ∧ (1-x)+ -X t w < 0) ↔ (0 < t ∧ 1 < x+X t w)
    constructor
    · rintro ⟨ht,h⟩; exact ⟨ht,by linarith⟩
    · rintro ⟨ht,h⟩; exact ⟨ht,by linarith⟩
  have hPos (t : NNReal) (w : Ω) : (1-x)+N t w - 1 = -(x+X t w) := by dsimp [N]; ring
  have hNeg (t : NNReal) (w : Ω) : -((1-x)+N t w) = x+X t w - 1 := by dsimp [N]; ring
  change
    firstUpOfOne N (1-x) = firstDownOfZero X x ∧
    firstDownOfZero N (1-x) = firstUpOfOne X x ∧
    upperExitOvershootLaw P N (1-x) = lowerExitOvershootLaw P X x ∧
    lowerExitOvershootLaw P N (1-x) = upperExitOvershootLaw P X x
  refine ⟨hU,hD,?_,?_⟩
  · unfold upperExitOvershootLaw lowerExitOvershootLaw
    rw [hU,hD]
    congr 1
    funext w
    exact hPos _ w
  · unfold upperExitOvershootLaw lowerExitOvershootLaw
    rw [hU,hD]
    congr 1
    funext w
    exact hNeg _ w

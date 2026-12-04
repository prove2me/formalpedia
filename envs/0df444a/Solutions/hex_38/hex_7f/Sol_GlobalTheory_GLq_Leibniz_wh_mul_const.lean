-- Prove2me | solution 1 for GlobalTheory.GLq.Leibniz.wh_mul_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:03:21.59633+00:00
-- url     : https://prove2.me/submissions/ce9f57e7-418f-43e7-933c-522983ff9ac2

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_99.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionCuspidalProductSumSubset
import Definitions.hex_c6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMul
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvari
import Definitions.hex_ce.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BernsteinZelevinskyDerivativeHarishChandraProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Leibniz
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.Leibniz
theorem _root_.solution (ψ : AddChar (ZMod g) ℂ) {n : ℕ} (c : ℂ) (f : Gn g n → ℂ) :
    wh ψ (fun x => f x * c) = wh ψ f * c := by
  unfold wh tr
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring
end GlobalTheory.GLq.Leibniz

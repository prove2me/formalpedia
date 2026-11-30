-- Prove2me | solution 1 for PositivityTheory.KB.BlockEvaluationBounds.wRot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:19.158841+00:00
-- url     : https://prove2.me/submissions/ac8cf35a-b631-4322-b2bf-654ed0c38fb2

import Definitions.hex_8b.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_WOneOdd
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Definitions.hex_0e.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_Weights

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockEvaluationBounds
open BlockInvariants BlockInvariants.AlternatingWeights
open AlternatingWeights
namespace PositivityTheory.KB.BlockEvaluationBounds
theorem _root_.solution : WRot := by
  intro q hq
  have hs : ∀ x y : Fin q, (finRotate q).SameCycle x y := by
    intro x y
    rcases q with _ | _ | n
    · exact x.elim0
    · obtain rfl : x = y := Fin.ext (by have := x.2; have := y.2; omega)
      exact Equiv.Perm.SameCycle.refl _ _
    · exact isCycle_finRotate.sameCycle
        (by rw [← Equiv.Perm.mem_support, support_finRotate]; exact Finset.mem_univ _)
        (by rw [← Equiv.Perm.mem_support, support_finRotate]; exact Finset.mem_univ _)
  rw [ncyc, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Quotient.inductionOn₂ a b (fun x y => Quotient.sound (hs x y))⟩,
    ⟨Quotient.mk _ ⟨0, hq⟩⟩⟩
end PositivityTheory.KB.BlockEvaluationBounds

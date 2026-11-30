-- Prove2me | solution 1 for PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights.const_of_cycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:37:09.582306+00:00
-- url     : https://prove2.me/submissions/27698452-b7ba-4813-8c40-fa7cb3fb4432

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
open PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights
theorem _root_.solution {q : ℕ} {α : Type} (σ : Equiv.Perm (Fin q)) (w : Fin q → α)
    (hw : ∀ i, w (σ i) = w i) (a b : Fin q) (hab : σ.SameCycle a b) : w a = w b := by
  obtain ⟨k, rfl⟩ := hab
  have key : ∀ n : ℕ, ∀ x, w ((σ ^ n) x) = w x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hw, ih]
  rcases k with n | n
  · simp only [Int.ofNat_eq_coe, zpow_natCast]
    exact (key n a).symm
  · have e : (σ ^ (n + 1)) ((σ ^ (n + 1))⁻¹ a) = a := by simp
    rw [zpow_negSucc, ← key (n + 1) ((σ ^ (n + 1))⁻¹ a), e]
end PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights

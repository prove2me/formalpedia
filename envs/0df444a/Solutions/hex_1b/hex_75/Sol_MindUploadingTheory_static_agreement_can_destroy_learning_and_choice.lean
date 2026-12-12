-- Prove2me | solution 1 for MindUploadingTheory.static_agreement_can_destroy_learning_and_choice
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:10:36.655591+00:00
-- url     : https://prove2.me/submissions/4026aa58-2284-4260-95bc-ee2440ead4f2

import Definitions.hex_56.hex_ec.Def_MUT_ValueUpdateFidelity
open MindUploadingTheory

theorem solution :
    mutLearningValueModel.preference (false, true) =
      mutFrozenValueModel.preference (false, true) ∧
    (∀ m, mutSelfValue mutLearningValueModel (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => ([] : List Bool)) (fun _ a => if a then (1 : ℝ) else 0)
      (false, true) m =
      mutSelfValue mutFrozenValueModel (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => ([] : List Bool)) (fun _ a => if a then (1 : ℝ) else 0)
      (false, true) m) ∧
    mutSelfValue mutLearningValueModel (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => [true]) (fun _ a => if a then (1 : ℝ) else 0)
      (false, true) false = 1 ∧
    mutSelfValue mutLearningValueModel (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => [true]) (fun _ a => if a then (1 : ℝ) else 0)
      (false, true) true = 0 ∧
    (∀ m, mutSelfValue mutFrozenValueModel (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => [true]) (fun _ a => if a then (1 : ℝ) else 0)
      (false, true) m = 0) ∧
    finiteTV
      (mutLearningValueModel.preference
        (mutValueRun mutLearningValueModel.update (false, true) [true]))
      (mutFrozenValueModel.preference
        (mutValueRun mutFrozenValueModel.update (false, true) [true])) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · intro m; cases m <;> simp [mutSelfValue, mutLearningValueModel, mutFrozenValueModel, mutValueRun]
  · simp [mutSelfValue, mutLearningValueModel, mutFrozenValueModel, mutValueRun]
  · simp [mutSelfValue, mutLearningValueModel, mutFrozenValueModel, mutValueRun]
  · intro m; cases m <;> simp [mutSelfValue, mutLearningValueModel, mutFrozenValueModel, mutValueRun]
  · simp [finiteTV, mutLearningValueModel, mutFrozenValueModel, mutValueRun]



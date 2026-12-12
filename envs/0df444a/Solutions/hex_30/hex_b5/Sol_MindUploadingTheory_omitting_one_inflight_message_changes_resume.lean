-- Prove2me | solution 1 for MindUploadingTheory.omitting_one_inflight_message_changes_resume
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:43:54.223608+00:00
-- url     : https://prove2.me/submissions/f06a3d44-8536-466e-81fb-9def2c32f5cd

import Definitions.hex_d2.hex_7c.Def_MUT_ConsistentSnapshots

open MindUploadingTheory

theorem solution :
    let resume : Finset Unit → ℕ := fun pending => if () ∈ pending then 1 else 0
    mutPendingMessages (fun a : MUTMessageAction Unit => a) [.send ()] = {()} ∧
    resume (mutPendingMessages (fun a : MUTMessageAction Unit => a) [.send ()]) = 1 ∧
    resume ∅ = 0 := by
  simp [mutPendingMessages, mutPendingStep]

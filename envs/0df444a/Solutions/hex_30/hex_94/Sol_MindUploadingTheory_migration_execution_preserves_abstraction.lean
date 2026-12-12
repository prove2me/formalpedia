-- Prove2me | solution 1 for MindUploadingTheory.migration_execution_preserves_abstraction
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:50:08.945823+00:00
-- url     : https://prove2.me/submissions/cd95aa8f-eb54-4529-828d-4ef8a0fd2cb1

import Definitions.hex_a6.hex_b3.Def_MUT_VersionedExecution

open MindUploadingTheory

theorem solution
    {X : ℕ → Type} {Z U : Type}
    (migrate : (i : ℕ) → X i → X (i + 1))
    (update : (i : ℕ) → X i → U → X i)
    (abstractUpdate : Z → U → Z)
    (α : (i : ℕ) → X i → Z)
    (hmigrate : ∀ i x, α (i + 1) (migrate i x) = α i x)
    (hupdate : ∀ i x u,
      α i (update i x u) = abstractUpdate (α i x) u)
    (start : Sigma X) (events : List (Option U)) :
    let finish := events.foldl (versionedStep migrate update) start
    α finish.1 finish.2 =
      events.foldl (abstractStep abstractUpdate) (α start.1 start.2) := by
  dsimp only
  induction events generalizing start with
  | nil => rfl
  | cons event events ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases event <;> simp [versionedStep, abstractStep, hmigrate, hupdate]

-- Prove2me | solution 1 for MindUploadingTheory.external_replay_exactly_once
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:45:18.898411+00:00
-- url     : https://prove2.me/submissions/7d9ea0dc-cc8d-4d25-b066-9966fbc25a9d

import Definitions.hex_d2.hex_7c.Def_MUT_ConsistentSnapshots

open MindUploadingTheory

theorem solution {I : Type} [DecidableEq I]
    (seen : Finset I) (counts : I → ℕ) (requests : List I) :
    (mutExternalReplay (seen, counts) requests).1 = seen ∪ requests.toFinset ∧
    ∀ i, (mutExternalReplay (seen, counts) requests).2 i =
      counts i + if i ∈ requests ∧ i ∉ seen then 1 else 0 := by
  induction requests generalizing seen counts with
  | nil => simp [mutExternalReplay]
  | cons a l ih =>
    by_cases h : a ∈ seen
    · have he : mutExternalReplay (seen, counts) (a :: l) =
          mutExternalReplay (seen, counts) l := by
        simp [mutExternalReplay, mutExternalCommit, h]
      rw [he, (ih seen counts).1]
      constructor
      · ext i
        by_cases hi : i = a
        · subst i; simp [h]
        · simp [hi]
      · intro i
        rw [(ih seen counts).2 i]
        by_cases hi : i = a
        · subst i; simp [h]
        · simp [hi]
    · let next (i : I) := counts i + if i = a then 1 else 0
      have he : mutExternalReplay (seen, counts) (a :: l) =
          mutExternalReplay (insert a seen, next) l := by
        simp [mutExternalReplay, mutExternalCommit, h, next]
      rw [he, (ih (insert a seen) next).1]
      constructor
      · ext i
        by_cases hi : i = a
        · subst i; simp
        · simp [hi]
      · intro i
        rw [(ih (insert a seen) next).2 i]
        by_cases hi : i = a
        · subst i; simp [next, h]
        · simp [next, hi]

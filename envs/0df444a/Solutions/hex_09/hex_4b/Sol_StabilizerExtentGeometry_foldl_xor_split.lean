-- Prove2me | solution 1 for StabilizerExtentGeometry.foldl_xor_split
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:05:20.333287+00:00
-- url     : https://prove2.me/submissions/bbbc44cd-c693-4a3a-94ce-a06b8f8f4698

import Mathlib.Tactic

theorem solution {α : Type} (f g : α → Bool) :
    ∀ (l : List α) (a b : Bool),
      l.foldl (fun acc x => xor acc (xor (f x) (g x))) (xor a b) =
      xor (l.foldl (fun acc x => xor acc (f x)) a) (l.foldl (fun acc x => xor acc (g x)) b) := by
  intro l
  induction l with
  | nil => intro a b; rfl
  | cons x t ih =>
    intro a b
    simp only [List.foldl_cons]
    have := ih (xor a (f x)) (xor b (g x))
    rw [← this]
    congr 1
    cases a <;> cases b <;> cases f x <;> cases g x <;> rfl

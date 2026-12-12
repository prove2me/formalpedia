-- Prove2me | solution 2 for StabilizerExtentGeometry.foldl_xor_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:06:01.843902+00:00
-- url     : https://prove2.me/submissions/228681fe-91d2-4e52-8b5d-eb8d5048228d

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution {α : Type} (f g : α → Bool) :
    ∀ (l : List α) (a b : Bool),
      l.foldl (fun acc x => xor acc (xor (f x) (g x))) (xor a b) =
      xor (l.foldl (fun acc x => xor acc (f x)) a) (l.foldl (fun acc x => xor acc (g x)) b) := by
  intro l
  induction l with
  | nil => intro a b; rfl
  | cons x xs ih =>
    intro a b
    simp only [List.foldl]
    have hrearr : xor (xor a b) (xor (f x) (g x)) = xor (xor a (f x)) (xor b (g x)) := by
      cases a <;> cases b <;> cases f x <;> cases g x <;> rfl
    rw [hrearr]
    exact ih (xor a (f x)) (xor b (g x))

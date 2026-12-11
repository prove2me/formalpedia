-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JoinSatPf.sum_map_map
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T06:28:42.040912+00:00
-- url     : https://prove2.me/submissions/88f98c94-bfe1-4dbd-bc34-1c6d47eac93c

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

theorem solution (f : ℂˣ → ℂˣ) (l : List (Multiset ℂˣ)) :
    (l.map (Multiset.map f)).sum = l.sum.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, Multiset.map_add]

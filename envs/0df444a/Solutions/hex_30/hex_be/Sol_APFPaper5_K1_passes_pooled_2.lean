-- Prove2me | solution 2 for APFPaper5.K1.passes_pooled
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:36.255733+00:00
-- url     : https://prove2.me/submissions/50bf3acb-4273-459d-aa9f-4d9d74ec10b7


set_option autoImplicit false

universe u
theorem solution {Run : Type u} (passes : Run → Bool) (A B : List Run) :
    (A ++ B).countP passes = A.countP passes + B.countP passes := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 1 for JoinMultipartiteSNFCore.two_cone_odd_wheel_const
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:15:03.708002+00:00
-- url     : https://prove2.me/submissions/de6b3fa0-8c65-4f32-86be-d5c43d7c3759


theorem solution (m : Nat) :
    4 * (2 - 1) - (2 - 2) * m = 4 := by
  intros
  first | omega | decide | simp | (simp; omega) | grind
#print axioms solution

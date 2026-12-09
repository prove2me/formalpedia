-- Prove2me | solution 1 for JoinMultipartiteSNFCore.gen_wheel_even_count
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:15:11.005546+00:00
-- url     : https://prove2.me/submissions/e3871176-b452-4f44-93f3-3dfad8d251e2


theorem solution (a s : Nat) (ha : a ≥ 1) (hs : s ≥ 2) :
    (a + 2 * s - 3) + 1 + 1 + 1 = a + 2 * s := by
  intros
  first | omega | decide | simp | (simp; omega) | grind
#print axioms solution

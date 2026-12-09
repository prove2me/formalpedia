-- Prove2me | solution 1 for JoinMultipartiteSNFCore.gen_wheel_odd_count
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:15:13.444754+00:00
-- url     : https://prove2.me/submissions/74f97a9e-c2f9-4eed-b2cd-06f006b6ac2d


theorem solution (a m : Nat) (ha : a ≥ 1) (hm : m ≥ 3) :
    (a + m - 1) + 1 = a + m := by
  intros
  first | omega | decide | simp | (simp; omega) | grind
#print axioms solution

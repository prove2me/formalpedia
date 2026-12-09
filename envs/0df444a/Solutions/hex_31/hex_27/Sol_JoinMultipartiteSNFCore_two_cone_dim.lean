-- Prove2me | solution 1 for JoinMultipartiteSNFCore.two_cone_dim
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:12:49.467384+00:00
-- url     : https://prove2.me/submissions/224f0c43-252d-45a1-a7f7-43129a61d460


theorem solution (m : Nat) : 2 + m = m + 2 := by
  intros
  first | omega | decide | grind
#print axioms solution

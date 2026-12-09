-- Prove2me | solution 2 for JoinMultipartiteSNFCore.two_cone_odd_wheel_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:19:00.426462+00:00
-- url     : https://prove2.me/submissions/bbce73ad-2b67-4511-a23e-8c05b94ec563

theorem solution (m : Nat) :
    4 * (2 - 1) - (2 - 2) * m = 4 := by
  simp

-- Prove2me | solution 1 for F137IGraphCompanionCore.gp_n2_phi10_constant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:11:39.440405+00:00
-- url     : https://prove2.me/submissions/972b4bd7-e1e8-4bae-931d-00c1fa4de679

theorem solution (z : Int) :
    (z * z - z - 7) - (z * z - z - 1) = -6 := by omega

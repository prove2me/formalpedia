-- Prove2me | solution 1 for FrontierF135.halved_basis_coord_recon
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:29:26.434674+00:00
-- url     : https://prove2.me/submissions/75ec7c06-56ec-42b2-84b0-a863143b882d

theorem solution (e0 e1 ed : Int) :
    (e0 + ed) + (e1 + ed) - (e0 + e1) = 2 * ed := by omega

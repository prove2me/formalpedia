-- Prove2me | solution 1 for F140GrassmannPolarSNF.wq_laplacian_eig_product
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:38:08.671945+00:00
-- url     : https://prove2.me/submissions/7590bdf7-fa04-4459-8628-10a8370ee3fb

import Mathlib.Tactic

theorem solution (q : Int) :
    (q * (q + 1) - (q - 1)) * (q * (q + 1) + (q + 1)) = (q * q + 1) * ((q + 1) * (q + 1)) := by
  ring

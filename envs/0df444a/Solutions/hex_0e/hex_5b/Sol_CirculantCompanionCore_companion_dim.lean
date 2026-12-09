-- Prove2me | solution 1 for CirculantCompanionCore.companion_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:37:32.598645+00:00
-- url     : https://prove2.me/submissions/81e379ff-5d2d-4531-bcc3-df95d5eaf366

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem solution (n d : Nat) (h : d ≤ n) :
    (n - d) + d = n := by
  omega

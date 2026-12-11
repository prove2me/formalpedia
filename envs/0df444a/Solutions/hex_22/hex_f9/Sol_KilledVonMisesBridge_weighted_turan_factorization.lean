-- Prove2me | solution 1 for KilledVonMisesBridge.weighted_turan_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:05:02.464958+00:00
-- url     : https://prove2.me/submissions/7adb9849-1eca-45db-afdb-47dbd938a166

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (m u v c : Rat) :
    deltaExpanded m u v c = deltaFactored m u v c := by
  unfold deltaExpanded deltaFactored
  grind

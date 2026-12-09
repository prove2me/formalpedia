-- Prove2me | solution 1 for DistanceLaplacianCritical.hamming_dvd_step1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:07:39.219403+00:00
-- url     : https://prove2.me/submissions/691f5b8b-1d24-4192-93e3-168853883bd2

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V

open DistanceLaplacianCritical

theorem solution (d q : Nat) :
    q ∣ d * (q - 1) * q :=
  Nat.dvd_mul_left q (d * (q - 1))

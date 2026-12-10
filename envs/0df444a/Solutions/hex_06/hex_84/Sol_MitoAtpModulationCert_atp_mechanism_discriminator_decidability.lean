-- Prove2me | solution 1 for MitoAtpModulationCert.atp_mechanism_discriminator_decidability
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:02:08.650227+00:00
-- url     : https://prove2.me/submissions/6a4a8fd1-4d22-489e-a0e4-fcd5000e2e92

import Mathlib
theorem solution :
    100 * 2591 > 176 * 1468 /\
    292 * 2547 < 7455 * 100 /\
    73400 * 100 < 7344000 /\
    1000 * 2 = 2000 := by
  norm_num

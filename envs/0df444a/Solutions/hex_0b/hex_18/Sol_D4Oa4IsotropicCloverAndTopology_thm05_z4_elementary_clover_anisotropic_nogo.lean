-- Prove2me | solution 1 for D4Oa4IsotropicCloverAndTopology.thm05_z4_elementary_clover_anisotropic_nogo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:39:17.349124+00:00
-- url     : https://prove2.me/submissions/61616045-4284-4999-8aae-0985ed1854c6

import Definitions.hex_b4.hex_6f.Def_D4Oa4IsotropicCloverAndTopology_93TV2F

set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000
open D4Oa4IsotropicCloverAndTopology

theorem solution : checkThm05 = true := by
  decide

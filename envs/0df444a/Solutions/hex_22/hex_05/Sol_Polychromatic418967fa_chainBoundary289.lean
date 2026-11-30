-- Prove2me | solution 1 for Polychromatic418967fa.chainBoundary289
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T21:35:09.55008+00:00
-- url     : https://prove2.me/submissions/bb1787dd-f6d6-41a7-a0f3-9ef6d8ac9bfa

import Definitions.hex_77.hex_10.Def_Polychromatic418967fa_Branch279
import Definitions.hex_a6.hex_4d.Def_Polychromatic418967fa_Branch280
import Definitions.hex_09.hex_ae.Def_Polychromatic418967fa_Branch281
import Definitions.hex_01.hex_ea.Def_Polychromatic418967fa_Branch282
import Definitions.hex_68.hex_95.Def_Polychromatic418967fa_Branch283
import Definitions.hex_56.hex_76.Def_Polychromatic418967fa_Branch284
import Definitions.hex_a8.hex_8c.Def_Polychromatic418967fa_Branch285
import Definitions.hex_3f.hex_94.Def_Polychromatic418967fa_Branch286
import Definitions.hex_7c.hex_06.Def_Polychromatic418967fa_Branch287
import Definitions.hex_d7.hex_a2.Def_Polychromatic418967fa_Branch288
import Theorems.hex_14.hex_eb.Thm_Polychromatic418967fa_chainBoundary279
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution : allC 289 :=
(allC_succ 288 Polychromatic418967fa.branch_288 (allC_succ 287 Polychromatic418967fa.branch_287 (allC_succ 286 Polychromatic418967fa.branch_286 (allC_succ 285 Polychromatic418967fa.branch_285 (allC_succ 284 Polychromatic418967fa.branch_284 (allC_succ 283 Polychromatic418967fa.branch_283 (allC_succ 282 Polychromatic418967fa.branch_282 (allC_succ 281 Polychromatic418967fa.branch_281 (allC_succ 280 Polychromatic418967fa.branch_280 (allC_succ 279 Polychromatic418967fa.branch_279 Polychromatic418967fa.chainBoundary279))))))))))

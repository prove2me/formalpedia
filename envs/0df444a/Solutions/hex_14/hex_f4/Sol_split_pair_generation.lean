-- Prove2me | solution 1 for split_pair_generation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:43:44.17259+00:00
-- url     : https://prove2.me/submissions/e85e9ba3-7f92-4b10-9e8a-e6f6a0bb6142

import Mathlib
import Definitions.hex_df.hex_cf.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqPairGlue
import Definitions.hex_2f.hex_95.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqPairLocal
import Definitions.hex_3f.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitPairGen
import Theorems.hex_9d.hex_8e.Thm_square_pair_glue
import Theorems.hex_5b.hex_4c.Thm_square_pair_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : Formalism.L2.PairingIndexBounds.Eq.SqG.SplitPairGen := square_pair_glue square_pair_local

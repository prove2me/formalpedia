-- Prove2me | solution 1 for Formalism.BasicNotions.Ranks.NF_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:25:35.556259+00:00
-- url     : https://prove2.me/submissions/24a56317-3aac-4f1f-8bab-d24e0ac2d2e0

import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_af.hex_6d.Def_Formalism_LocalRingCardinality_NFLeTwoMulTSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
namespace Ranks
theorem _root_.solution (R : Ranks) : R.NF ≤ 2 * R.N R.m := by
  have h := R.rank_add_five_le
  have h1 : R.t + (R.r + 6) + 1 ≤ 2 * (R.t + 1) := by unfold Ranks.r; omega
  have h2 : R.m * (R.t + (R.r + 6) + 1) ≤ R.m * (2 * (R.t + 1)) := Nat.mul_le_mul_left _ h1
  have h3 : R.m * (2 * (R.t + 1)) = 2 * (R.m * (R.t + 1)) := by ring
  unfold Ranks.NF Ranks.N
  omega
end Ranks
end Formalism.BasicNotions

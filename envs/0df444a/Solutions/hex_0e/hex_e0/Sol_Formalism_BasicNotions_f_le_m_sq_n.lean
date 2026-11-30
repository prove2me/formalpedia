-- Prove2me | solution 1 for Formalism.BasicNotions.f_le_m_sq_n
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:26:15.055972+00:00
-- url     : https://prove2.me/submissions/7bebf734-4393-4a82-9e84-265498b1390c

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField
open LevelStarExponents
namespace Formalism.BasicNotions
theorem _root_.solution (R : Ranks) : R.f ≤ R.m ^ 2 * R.n := by
  unfold Ranks.f
  have h := R.two_le_m
  have : 4 ≤ R.m ^ 2 := by nlinarith
  nlinarith
end Formalism.BasicNotions

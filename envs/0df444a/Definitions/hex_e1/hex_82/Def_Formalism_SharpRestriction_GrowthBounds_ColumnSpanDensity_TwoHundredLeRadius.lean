-- Prove2me | Definitions.hex_e1.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:08:02.027047+00:00
-- url     : https://prove2.me/theorems/e18243bf-918b-4cf0-934d-a989dd0aea2e
-- title:
--   Two Hundred Le Radius
-- statement:
--   Definitions and structural lemmas for Two Hundred Le Radius, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TwoHundredLeRadius.lean

import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
def Cst.TM (K : Cst) : ℝ := max K.TLP (max (4 * K.CH + 1) (2 * K.Cm + 24))
end Formalism.MainNotions.flipOneThree.Pf
end



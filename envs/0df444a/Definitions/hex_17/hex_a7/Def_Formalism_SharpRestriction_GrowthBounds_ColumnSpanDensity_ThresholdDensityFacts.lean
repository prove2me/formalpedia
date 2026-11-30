-- Prove2me | Definitions.hex_17.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThresholdDensityFacts
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThresholdDensityFacts
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:58:22.530214+00:00
-- url     : https://prove2.me/theorems/17a7b8c7-ef62-5a4e-a6ca-7576fcaa51d0
-- title:
--   Threshold Density Facts
-- statement:
--   Definitions and structural lemmas for Threshold Density Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ThresholdDensityFacts.lean

import Definitions.hex_fd.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensAbs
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
def Cst.TM2 (K : Cst) : ℝ := max K.TLP 400
end Formalism.MainNotions.flipOneThree.Pf
end



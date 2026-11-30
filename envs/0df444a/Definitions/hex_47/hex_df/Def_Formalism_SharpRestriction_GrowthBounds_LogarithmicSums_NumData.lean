-- Prove2me | Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
-- name    : Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T05:56:59.880207+00:00
-- url     : https://prove2.me/theorems/47df92c1-8a8d-4140-b017-b5fd71e3db33
-- title:
--   Num Data
-- statement:
--   Definitions and structural lemmas for Num Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NumData.lean

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
namespace Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
def rE (eps : ℝ) : ℕ := ⌈8 * (2 + 8 * eps + 2) / eps⌉₊ + 1
end Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
end



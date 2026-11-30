-- Prove2me | Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:51:20.256393+00:00
-- url     : https://prove2.me/theorems/8fa1e98b-4aa9-5d9e-ada6-579ca63bc3f6
-- title:
--   Threshold Lower Bounds
-- statement:
--   Definitions and structural lemmas for Threshold Lower Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdLowerBounds.lean

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
def T2 (CE1 CE2 Cc H : ℝ) : ℝ := 1000 * (CE1 + CE2 + 1) * (Cc + 1) * H
namespace Std
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
end Std
end Formalism.MainNotions.ColumnSystems.Pf



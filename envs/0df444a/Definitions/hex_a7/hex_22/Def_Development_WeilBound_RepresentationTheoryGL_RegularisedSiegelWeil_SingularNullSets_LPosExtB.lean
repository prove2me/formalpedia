-- Prove2me | Definitions.hex_a7.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtB
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:57:31.347691+00:00
-- url     : https://prove2.me/theorems/a722aae9-31c5-5906-85c8-f0c911151048
-- title:
--   LPos Ext B
-- statement:
--   Definitions and structural lemmas for LPos Ext B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LPosExtB.lean

import Definitions.hex_13.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtA
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set MeasureTheory CompactlySupported
namespace PositivityTheory.Rg.Rsw.L.LPosExt
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
variable [BorelSpace X]
end PositivityTheory.Rg.Rsw.L.LPosExt



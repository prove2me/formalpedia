-- Prove2me | Definitions.hex_87.hex_4e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbLoc
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbLoc
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:37:33.965002+00:00
-- url     : https://prove2.me/theorems/874e5327-c1ce-501c-afff-53caee8f68a1
-- title:
--   Flagb Loc
-- statement:
--   Definitions and structural lemmas for Flagb Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbLoc.lean

import Mathlib
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.HtPt.Flagb
open AlgebraicGeometry CategoryTheory NumberField GlobalTheory.CompanionTheory.Ar
variable {Ω L : Type} [Field Ω] [AddCommGroup L] [Module Ω L]
end PositivityTheory.HtPt.Flagb



-- Prove2me | Definitions.hex_5e.hex_55.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BtLink
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_BtLink
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:58:45.758819+00:00
-- url     : https://prove2.me/theorems/5e558bd6-a12d-5e68-82ff-dc33699445db
-- title:
--   Bt Link
-- statement:
--   Definitions and structural lemmas for Bt Link, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/BtLink.lean

import Definitions.hex_39.hex_5d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twexists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.HtPt.Twexists
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Tors ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
end PositivityTheory.HtPt.Twexists



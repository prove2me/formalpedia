-- Prove2me | Definitions.hex_b8.hex_a4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsIncl
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsIncl
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T15:46:32.627343+00:00
-- url     : https://prove2.me/theorems/b8a4228f-cfb4-5ce0-a85e-4a19f9df1234
-- title:
--   Exists Incl
-- statement:
--   Definitions and structural lemmas for Exists Incl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsIncl.lean

import Definitions.hex_96.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GiResGeo
import Definitions.hex_15.hex_42.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GiResAlg
import Definitions.hex_56.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twpdiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar.BT.SubOrder PositivityTheory.HtPt.Twhopf
namespace PositivityTheory.HtPt.Gi
section Sec
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] [Finite T] (Γ : QFGroup R T)
  (U : Γ.G.left.Opens)
end Sec
end PositivityTheory.HtPt.Gi



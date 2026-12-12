-- Prove2me | Definitions.hex_3d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymplecticLevelOfPulledBackObject
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymplecticLevelOfPulledBackObject
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:36:40.72192+00:00
-- url     : https://prove2.me/theorems/3d1e6314-d704-57b5-b602-c7041bffa0d0
-- title:
--   Is Symplectic Level Of Pulled Back Object
-- statement:
--   Definitions and structural lemmas for Is Symplectic Level Of Pulled Back Object, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSymplecticLevelOfPulledBackObject.lean

import Mathlib
import Definitions.hex_d1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaAwayPowSelf
import Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeOfIsPullback
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsIffOfIsGrpPullbackComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.HTSympCover
namespace GlobalTheory.HTSympCover
end GlobalTheory.HTSympCover



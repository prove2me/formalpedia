-- Prove2me | Definitions.hex_54.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjGenericOfCube
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjGenericOfCube
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:26:11.693659+00:00
-- url     : https://prove2.me/theorems/547a8ed6-6874-5251-b347-938be5f33a06
-- title:
--   Rosati Adj Generic Of Cube
-- statement:
--   Definitions and structural lemmas for Rosati Adj Generic Of Cube, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiAdjGenericOfCube.lean

import Definitions.hex_3a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEndOfPadd
import Definitions.hex_0f.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinEndOfOLinear
import Definitions.hex_34.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjointAbelianPartAndClassifyingMapLinear
import Definitions.hex_6a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGenRosati
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum.RosGeneric
end GlobalTheory.Mum.RosGeneric



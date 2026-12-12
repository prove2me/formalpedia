-- Prove2me | Definitions.hex_1c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorOffClosedFibreDescended
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorOffClosedFibreDescended
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:32:59.358776+00:00
-- url     : https://prove2.me/theorems/1c8291e4-01ce-527f-a29b-d21287701e00
-- title:
--   Exists Generator Off Closed Fibre Descended
-- statement:
--   Definitions and structural lemmas for Exists Generator Off Closed Fibre Descended, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorOffClosedFibreDescended.lean

import Mathlib
import Definitions.hex_79.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenFarSet
import Definitions.hex_30.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGroupSectionsDenseInFibresStatement
import Definitions.hex_e2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorOfTheoremOfCubeTenPointsStatement
import Definitions.hex_d0.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleSpaceFibreSemiAbelianFieldPointStatement
import Definitions.hex_e9.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackPointsLiftMulInvStatement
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
noncomputable section
namespace GlobalTheory.Mum.OffClosed
end GlobalTheory.Mum.OffClosed



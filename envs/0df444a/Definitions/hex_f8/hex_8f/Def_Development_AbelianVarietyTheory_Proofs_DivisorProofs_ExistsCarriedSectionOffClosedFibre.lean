-- Prove2me | Definitions.hex_f8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedSectionOffClosedFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedSectionOffClosedFibre
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T02:02:54.702576+00:00
-- url     : https://prove2.me/theorems/f88ffe52-f789-5e4f-b746-7e3c182a0e19
-- title:
--   Exists Carried Section Off Closed Fibre
-- statement:
--   Definitions and structural lemmas for Exists Carried Section Off Closed Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCarriedSectionOffClosedFibre.lean

import Mathlib
import Definitions.hex_bc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarriedOver
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupPullbackTripleProductMapLift
import Definitions.hex_1c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorOffClosedFibreDescended
import Definitions.hex_1f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedSectionNonzeroNearClosedFibreStatement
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
namespace GlobalTheory.Mum
open CubeCarried
end GlobalTheory.Mum



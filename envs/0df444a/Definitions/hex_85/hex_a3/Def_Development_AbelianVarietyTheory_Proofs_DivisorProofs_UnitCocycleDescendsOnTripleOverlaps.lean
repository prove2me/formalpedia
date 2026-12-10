-- Prove2me | Definitions.hex_85.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitCocycleDescendsOnTripleOverlaps
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitCocycleDescendsOnTripleOverlaps
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T05:08:14.170248+00:00
-- url     : https://prove2.me/theorems/85a3f1a5-e35d-5d7c-9bf4-6db88c131b67
-- title:
--   Unit Cocycle Descends On Triple Overlaps
-- statement:
--   Definitions and structural lemmas for Unit Cocycle Descends On Triple Overlaps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitCocycleDescendsOnTripleOverlaps.lean

import Definitions.hex_52.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescCocycle
import Definitions.hex_7b.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_Affine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LBDescent
open TensorProduct
namespace GlobalTheory.LBDescent.CocycleTensor
end GlobalTheory.LBDescent.CocycleTensor



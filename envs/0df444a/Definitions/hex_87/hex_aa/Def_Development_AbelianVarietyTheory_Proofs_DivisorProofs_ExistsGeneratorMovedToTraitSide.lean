-- Prove2me | Definitions.hex_87.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorMovedToTraitSide
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorMovedToTraitSide
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:29:04.603054+00:00
-- url     : https://prove2.me/theorems/87aa2ac1-a477-5732-a1e8-ccfe2f1e275c
-- title:
--   Exists Generator Moved To Trait Side
-- statement:
--   Definitions and structural lemmas for Exists Generator Moved To Trait Side, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorMovedToTraitSide.lean

import Mathlib
import Definitions.hex_b7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportSymmetricLiftsThetaGroupTraitImports
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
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
open GlobalTheory.Mum GlobalTheory.ThetaMove
namespace GlobalTheory.ThetaMove
end GlobalTheory.ThetaMove



-- Prove2me | Definitions.hex_cd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClosedStableSubgroupSemiAbelianNoTorsion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClosedStableSubgroupSemiAbelianNoTorsion
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T19:01:08.069412+00:00
-- url     : https://prove2.me/theorems/cd05bb18-20ac-5488-8d3f-d42acb060869
-- title:
--   Finite Closed Stable Subgroup Semi Abelian No Torsion
-- statement:
--   Definitions and structural lemmas for Finite Closed Stable Subgroup Semi Abelian No Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteClosedStableSubgroupSemiAbelianNoTorsion.lean

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePointsOfIsOpenImmersion
import Definitions.hex_b9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionTorusAndAbelianQuotientStatement
import Definitions.hex_2e.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClosedTorusSubgroupWithoutPiTorsionStatement
import Definitions.hex_b6.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClosedRingStableSubgroupAbelianNoTorsionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
namespace GlobalTheory.OStableClosed
open GlobalTheory.RationalPoint
end GlobalTheory.OStableClosed



-- Prove2me | Definitions.hex_66.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionTorusAndAbelianQuotient
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionTorusAndAbelianQuotient
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:36:44.325573+00:00
-- url     : https://prove2.me/theorems/6680c9ce-871b-5e2e-8dc8-2d5dea5cace8
-- title:
--   Exists Ring Action Torus And Abelian Quotient
-- statement:
--   Definitions and structural lemmas for Exists Ring Action Torus And Abelian Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingActionTorusAndAbelianQuotient.lean

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePointsOfIsOpenImmersion
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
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
namespace GlobalTheory.SemiAbAct
end GlobalTheory.SemiAbAct



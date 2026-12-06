-- Prove2me | Definitions.hex_33.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfKillsIdealPowerTorsionSemiAbelian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfKillsIdealPowerTorsionSemiAbelian
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:14:13.381462+00:00
-- url     : https://prove2.me/theorems/332db2d6-2986-569f-885d-4df0ee150c9b
-- title:
--   Eq One Of Kills Ideal Power Torsion Semi Abelian
-- statement:
--   Definitions and structural lemmas for Eq One Of Kills Ideal Power Torsion Semi Abelian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfKillsIdealPowerTorsionSemiAbelian.lean

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePointsOfIsOpenImmersion
import Definitions.hex_27.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClosedStableSubgroupSemiAbelianNoTorsionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Topology TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
namespace GlobalTheory.IdealTorsion
open RationalPoint GlobalTheory.TorsionDense
open scoped nonZeroDivisors
end GlobalTheory.IdealTorsion
namespace GlobalTheory.IdealTorsion
open RationalPoint GlobalTheory.TorsionDense
end GlobalTheory.IdealTorsion



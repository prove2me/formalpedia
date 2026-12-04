-- Prove2me | Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:32:47.089824+00:00
-- url     : https://prove2.me/theorems/4d39570b-61aa-5dca-b1c1-aebb16020587
-- title:
--   Finrank Finite Flat Torsion Subscheme Eq Card Points
-- statement:
--   Definitions and structural lemmas for Finrank Finite Flat Torsion Subscheme Eq Card Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankFiniteFlatTorsionSubschemeEqCardPoints.lean

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TorsionRank
end GlobalTheory.TorsionRank



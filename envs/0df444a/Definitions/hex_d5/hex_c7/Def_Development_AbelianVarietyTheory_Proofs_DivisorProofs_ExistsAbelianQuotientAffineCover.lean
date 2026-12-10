-- Prove2me | Definitions.hex_d5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianQuotientAffineCover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianQuotientAffineCover
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:27:01.130399+00:00
-- url     : https://prove2.me/theorems/d5c75f4d-a366-57a9-9b83-d682bece950a
-- title:
--   Exists Abelian Quotient Affine Cover
-- statement:
--   Definitions and structural lemmas for Exists Abelian Quotient Affine Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAbelianQuotientAffineCover.lean

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_23.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientAbelianSchemeFiniteFlatSubgroup
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AbQuotientLocal
end GlobalTheory.AbQuotientLocal



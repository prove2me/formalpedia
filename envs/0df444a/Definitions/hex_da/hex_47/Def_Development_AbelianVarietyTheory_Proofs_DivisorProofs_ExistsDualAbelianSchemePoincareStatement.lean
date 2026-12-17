-- Prove2me | Definitions.hex_da.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualAbelianSchemePoincareStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualAbelianSchemePoincareStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:35:57.113789+00:00
-- url     : https://prove2.me/theorems/da4794aa-66d4-50dc-acbc-6d2f34fa8f72
-- title:
--   Exists Dual Abelian Scheme Poincare Statement
-- statement:
--   Definitions and structural lemmas for Exists Dual Abelian Scheme Poincare Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualAbelianSchemePoincareStatement.lean

import Mathlib
import Definitions.hex_e5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualAbelianSchemePoincare
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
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



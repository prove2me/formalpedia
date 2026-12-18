-- Prove2me | Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualAbelianSchemeExistsBiduality
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualAbelianSchemeExistsBiduality
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:02:31.973163+00:00
-- url     : https://prove2.me/theorems/c58525f3-9d3e-55df-9cc7-13799fd6fde9
-- title:
--   Dual Abelian Scheme Exists Biduality
-- statement:
--   Definitions and structural lemmas for Dual Abelian Scheme Exists Biduality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualAbelianSchemeExistsBiduality.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_da.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualAbelianSchemePoincareStatement
import Definitions.hex_d5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDualAbelianSchemePoincareSwapStatement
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
namespace GlobalTheory
end GlobalTheory



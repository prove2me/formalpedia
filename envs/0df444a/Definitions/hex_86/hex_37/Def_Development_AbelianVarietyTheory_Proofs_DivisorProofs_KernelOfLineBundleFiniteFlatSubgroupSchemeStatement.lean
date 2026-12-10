-- Prove2me | Definitions.hex_86.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOfLineBundleFiniteFlatSubgroupSchemeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOfLineBundleFiniteFlatSubgroupSchemeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T06:25:42.214964+00:00
-- url     : https://prove2.me/theorems/8637dd12-5ed0-57aa-b7c3-6d8e1a6927e8
-- title:
--   Kernel Of Line Bundle Finite Flat Subgroup Scheme Statement
-- statement:
--   Definitions and structural lemmas for Kernel Of Line Bundle Finite Flat Subgroup Scheme Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelOfLineBundleFiniteFlatSubgroupSchemeStatement.lean

import Mathlib
import Definitions.hex_60.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOfLineBundleFiniteFlatSubgroupScheme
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



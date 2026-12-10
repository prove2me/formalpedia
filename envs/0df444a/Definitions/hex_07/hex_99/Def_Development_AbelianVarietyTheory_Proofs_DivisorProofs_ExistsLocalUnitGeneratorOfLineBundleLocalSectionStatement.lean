-- Prove2me | Definitions.hex_07.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitGeneratorOfLineBundleLocalSectionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitGeneratorOfLineBundleLocalSectionStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T11:06:48.248776+00:00
-- url     : https://prove2.me/theorems/079984a7-c682-57ae-9ac8-e989ebb24cc8
-- title:
--   Exists Local Unit Generator Of Line Bundle Local Section Statement
-- statement:
--   Definitions and structural lemmas for Exists Local Unit Generator Of Line Bundle Local Section Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalUnitGeneratorOfLineBundleLocalSectionStatement.lean

import Mathlib
import Definitions.hex_f0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitGeneratorOfLineBundleLocalSection
import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsPatch
import Definitions.hex_34.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionFamilyZero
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



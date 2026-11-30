-- Prove2me | Definitions.hex_92.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedImmersionGenericUnitLocusStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedImmersionGenericUnitLocusStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:16:22.31973+00:00
-- url     : https://prove2.me/theorems/92d63574-5ea4-58b1-8e2c-b99e4774e297
-- title:
--   Closed Immersion Generic Unit Locus Statement
-- statement:
--   Definitions and structural lemmas for Closed Immersion Generic Unit Locus Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClosedImmersionGenericUnitLocusStatement.lean

import Mathlib
import Definitions.hex_1f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedImmersionGenericUnitLocus
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory



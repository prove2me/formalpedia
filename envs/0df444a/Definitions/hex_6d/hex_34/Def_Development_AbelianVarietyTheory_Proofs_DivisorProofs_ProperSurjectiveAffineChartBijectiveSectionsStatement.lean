-- Prove2me | Definitions.hex_6d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperSurjectiveAffineChartBijectiveSectionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperSurjectiveAffineChartBijectiveSectionsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:03:06.568961+00:00
-- url     : https://prove2.me/theorems/6d34a829-e8ce-5100-b3c4-a350c09e26cf
-- title:
--   Proper Surjective Affine Chart Bijective Sections Statement
-- statement:
--   Definitions and structural lemmas for Proper Surjective Affine Chart Bijective Sections Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProperSurjectiveAffineChartBijectiveSectionsStatement.lean

import Mathlib
import Definitions.hex_0f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperSurjectiveAffineChartBijectiveSections
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum



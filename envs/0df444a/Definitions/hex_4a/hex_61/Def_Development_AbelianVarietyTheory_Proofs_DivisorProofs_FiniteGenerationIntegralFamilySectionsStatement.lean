-- Prove2me | Definitions.hex_4a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGenerationIntegralFamilySectionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGenerationIntegralFamilySectionsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:31:48.732688+00:00
-- url     : https://prove2.me/theorems/4a6126f8-b829-574e-857e-e9b128d5a378
-- title:
--   Finite Generation Integral Family Sections Statement
-- statement:
--   Definitions and structural lemmas for Finite Generation Integral Family Sections Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteGenerationIntegralFamilySectionsStatement.lean

import Mathlib
import Definitions.hex_69.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGenerationIntegralFamilySections
import Definitions.hex_3f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinSubRange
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



-- Prove2me | Definitions.hex_9f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilComparisonGeneratorNormalisedZeroSectiStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilComparisonGeneratorNormalisedZeroSectiStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:55:58.0402+00:00
-- url     : https://prove2.me/theorems/9fef8d72-70f5-5cf9-ae9c-6aab5bb4b186
-- title:
--   Exists Weil Comparison Generator Normalised Zero Secti Statement
-- statement:
--   Definitions and structural lemmas for Exists Weil Comparison Generator Normalised Zero Secti Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeilComparisonGeneratorNormalisedZeroSectiStatement.lean

import Mathlib
import Definitions.hex_09.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilComparisonGeneratorNormalisedZeroSecti
import Definitions.hex_be.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.Mum.Two.WeilCmp



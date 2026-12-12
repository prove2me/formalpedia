-- Prove2me | Definitions.hex_be.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicIntegralReadingOfTrivialisationsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicIntegralReadingOfTrivialisationsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:01:56.668621+00:00
-- url     : https://prove2.me/theorems/be4a3f22-4e4e-54e8-8f1e-3ac35c11a5ad
-- title:
--   Exists Even Cubic Integral Reading Of Trivialisations Statement
-- statement:
--   Definitions and structural lemmas for Exists Even Cubic Integral Reading Of Trivialisations Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenCubicIntegralReadingOfTrivialisationsStatement.lean

import Mathlib
import Definitions.hex_d2.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicIntegralReadingOfTrivialisations
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_32.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PtR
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



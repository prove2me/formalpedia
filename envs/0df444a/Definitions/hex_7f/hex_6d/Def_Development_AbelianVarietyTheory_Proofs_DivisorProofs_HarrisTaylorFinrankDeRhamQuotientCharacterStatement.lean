-- Prove2me | Definitions.hex_7f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFinrankDeRhamQuotientCharacterStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFinrankDeRhamQuotientCharacterStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T05:08:42.687691+00:00
-- url     : https://prove2.me/theorems/7f6dcde4-9526-5904-a9d0-a40119b6caf0
-- title:
--   Harris Taylor Finrank De Rham Quotient Character Statement
-- statement:
--   Definitions and structural lemmas for Harris Taylor Finrank De Rham Quotient Character Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorFinrankDeRhamQuotientCharacterStatement.lean

import Mathlib
import Definitions.hex_9e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFinrankDeRhamQuotientCharacter
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham



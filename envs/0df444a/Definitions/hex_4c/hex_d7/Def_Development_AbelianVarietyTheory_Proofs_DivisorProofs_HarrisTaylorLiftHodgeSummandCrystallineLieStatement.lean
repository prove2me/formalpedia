-- Prove2me | Definitions.hex_4c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLiftHodgeSummandCrystallineLieStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLiftHodgeSummandCrystallineLieStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:00:17.344448+00:00
-- url     : https://prove2.me/theorems/4cd706bc-cf1b-51b8-a9d3-179c8ecb2587
-- title:
--   Harris Taylor Lift Hodge Summand Crystalline Lie Statement
-- statement:
--   Definitions and structural lemmas for Harris Taylor Lift Hodge Summand Crystalline Lie Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLiftHodgeSummandCrystallineLieStatement.lean

import Mathlib
import Definitions.hex_d5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLiftHodgeSummandCrystallineLie
import Mathlib
import Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingTsze
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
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



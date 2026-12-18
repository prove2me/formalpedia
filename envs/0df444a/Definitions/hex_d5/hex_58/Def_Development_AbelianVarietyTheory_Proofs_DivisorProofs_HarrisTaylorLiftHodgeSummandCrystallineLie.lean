-- Prove2me | Definitions.hex_d5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLiftHodgeSummandCrystallineLie
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLiftHodgeSummandCrystallineLie
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:34:11.505022+00:00
-- url     : https://prove2.me/theorems/d5587a7c-2045-547a-be82-c4028ae3e480
-- title:
--   Harris Taylor Lift Hodge Summand Crystalline Lie
-- statement:
--   Definitions and structural lemmas for Harris Taylor Lift Hodge Summand Crystalline Lie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLiftHodgeSummandCrystallineLie.lean

import Mathlib
import Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingTsze
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_0f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionModHodgeFiltration
import Definitions.hex_05.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructure
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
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
set_option autoImplicit false
namespace GlobalTheory.HTLiftLie
end GlobalTheory.HTLiftLie



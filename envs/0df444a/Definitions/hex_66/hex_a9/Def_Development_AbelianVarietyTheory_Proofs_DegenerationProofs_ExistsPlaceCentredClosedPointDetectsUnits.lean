-- Prove2me | Definitions.hex_66.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPlaceCentredClosedPointDetectsUnits
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPlaceCentredClosedPointDetectsUnits
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:09:11.192654+00:00
-- url     : https://prove2.me/theorems/66a9fffa-3aac-595e-b166-fe4bf28a03ab
-- title:
--   Exists Place Centred Closed Point Detects Units
-- statement:
--   Definitions and structural lemmas for Exists Place Centred Closed Point Detects Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPlaceCentredClosedPointDetectsUnits.lean

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_37.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IntegralClosureFiniteLocalOfIsAdicComplete
import Definitions.hex_49.hex_d2.Def_ReciprocityTheory_AdicCompleteness_IsAdicCompleteComapConstantCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
namespace GlobalTheory.CentredPlace
end GlobalTheory.CentredPlace



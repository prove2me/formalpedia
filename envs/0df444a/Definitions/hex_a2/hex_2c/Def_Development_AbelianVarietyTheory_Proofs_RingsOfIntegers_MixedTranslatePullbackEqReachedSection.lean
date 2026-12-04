-- Prove2me | Definitions.hex_a2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MixedTranslatePullbackEqReachedSection
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MixedTranslatePullbackEqReachedSection
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:09:23.785273+00:00
-- url     : https://prove2.me/theorems/a22cf2a0-4986-53c6-a27f-5321bcd23e6f
-- title:
--   Mixed Translate Pullback Eq Reached Section
-- statement:
--   Definitions and structural lemmas for Mixed Translate Pullback Eq Reached Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/MixedTranslatePullbackEqReachedSection.lean

import Mathlib
import Definitions.hex_d9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueNormalisedPullbackRationalNormStatement
import Definitions.hex_26.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsNormalisedPullbackSectionMulStatement
import Definitions.hex_33.hex_63.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueSymmetricTranslateOddLevelStatement
import Definitions.hex_0b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackCommutesSymmetricTranslationsStatement
import Definitions.hex_29.hex_14.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescripStatement
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
namespace GlobalTheory.PlaceInt
end GlobalTheory.PlaceInt



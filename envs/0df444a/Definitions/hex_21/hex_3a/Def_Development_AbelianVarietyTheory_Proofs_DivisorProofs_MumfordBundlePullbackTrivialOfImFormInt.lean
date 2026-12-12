-- Prove2me | Definitions.hex_21.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundlePullbackTrivialOfImFormInt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundlePullbackTrivialOfImFormInt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:33:49.205462+00:00
-- url     : https://prove2.me/theorems/213af4c9-e66c-57e3-ae9d-e8bf46f57e04
-- title:
--   Mumford Bundle Pullback Trivial Of Im Form Int
-- statement:
--   Definitions and structural lemmas for Mumford Bundle Pullback Trivial Of Im Form Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundlePullbackTrivialOfImFormInt.lean

import Mathlib
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_8f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMultiplierTrivialization
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishingBundleGenerated
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProjectiveOverRingByChartsAbelianVariety
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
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
open scoped Matrix
namespace GlobalTheory.TorusRM.KerTriv
open GlobalTheory.TorusRM.TransFrame
end GlobalTheory.TorusRM.KerTriv



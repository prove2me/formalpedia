-- Prove2me | Definitions.hex_8b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LevelBasisEqOfSameThetaPt
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LevelBasisEqOfSameThetaPt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:56:57.450054+00:00
-- url     : https://prove2.me/theorems/8b315428-1b6f-4ee1-b8b3-ebc3a0c5490f
-- title:
--   Level Basis Eq Of Same Theta Pt
-- statement:
--   Definitions and structural lemmas for Level Basis Eq Of Same Theta Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/LevelBasisEqOfSameThetaPt.lean

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_26.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroHalfStandardAltFormConstOfExponentOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TwoLevels
open ReciprocityTheory.ChartRestriction.G.Out ThetaCoord CommPairing GlobalLift VVRank
end GlobalTheory.TwoLevels
namespace GlobalTheory
end GlobalTheory



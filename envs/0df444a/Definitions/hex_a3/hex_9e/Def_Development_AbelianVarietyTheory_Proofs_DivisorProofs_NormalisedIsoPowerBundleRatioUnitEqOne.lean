-- Prove2me | Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedIsoPowerBundleRatioUnitEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedIsoPowerBundleRatioUnitEqOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T13:01:19.384297+00:00
-- url     : https://prove2.me/theorems/a39e38e1-bc5d-563d-948b-f944ad9a4ed6
-- title:
--   Normalised Iso Power Bundle Ratio Unit Eq One
-- statement:
--   Definitions and structural lemmas for Normalised Iso Power Bundle Ratio Unit Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedIsoPowerBundleRatioUnitEqOne.lean

import Mathlib
import Definitions.hex_cb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoLBCover
import Definitions.hex_0b.hex_a5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartFrameTrA
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniq
noncomputable section
namespace GlobalTheory.HomFixUnit
end GlobalTheory.HomFixUnit



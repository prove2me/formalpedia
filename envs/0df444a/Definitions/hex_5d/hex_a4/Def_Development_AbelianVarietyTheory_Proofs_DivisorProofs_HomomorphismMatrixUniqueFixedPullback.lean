-- Prove2me | Definitions.hex_5d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomomorphismMatrixUniqueFixedPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomomorphismMatrixUniqueFixedPullback
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T13:39:42.344131+00:00
-- url     : https://prove2.me/theorems/5da4d029-43a6-5d60-8bf9-bc7654d3cbb3
-- title:
--   Homomorphism Matrix Unique Fixed Pullback
-- statement:
--   Definitions and structural lemmas for Homomorphism Matrix Unique Fixed Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomomorphismMatrixUniqueFixedPullback.lean

import Mathlib
import Definitions.hex_cb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoLBCover
import Definitions.hex_75.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedIsoPowerBundleRatioUnitEqOneStatement
import Definitions.hex_61.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSectionsGroupSchemeStatement
import Definitions.hex_0b.hex_a5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartFrameTrA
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
namespace GlobalTheory.HomFixUniq
end GlobalTheory.HomFixUniq



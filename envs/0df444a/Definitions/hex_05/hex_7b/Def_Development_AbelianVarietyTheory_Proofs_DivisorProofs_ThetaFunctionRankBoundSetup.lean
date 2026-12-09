-- Prove2me | Definitions.hex_05.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionRankBoundSetup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionRankBoundSetup
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T17:58:47.71153+00:00
-- url     : https://prove2.me/theorems/057b4a9b-f41c-5d2f-a67d-f8a3f33cd922
-- title:
--   Theta Function Rank Bound Setup
-- statement:
--   Definitions and structural lemmas for Theta Function Rank Bound Setup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFunctionRankBoundSetup.lean

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaJetMeanL2Bound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.JetPlaceBound
end GlobalTheory.JetPlaceBound
end



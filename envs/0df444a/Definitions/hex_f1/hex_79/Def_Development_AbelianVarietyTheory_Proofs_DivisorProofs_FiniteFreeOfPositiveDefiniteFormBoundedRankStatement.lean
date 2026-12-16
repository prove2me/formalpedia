-- Prove2me | Definitions.hex_f1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeOfPositiveDefiniteFormBoundedRankStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeOfPositiveDefiniteFormBoundedRankStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:21:05.937807+00:00
-- url     : https://prove2.me/theorems/f179d833-eb7f-5368-a7c2-b7878304809b
-- title:
--   Finite Free Of Positive Definite Form Bounded Rank Statement
-- statement:
--   Definitions and structural lemmas for Finite Free Of Positive Definite Form Bounded Rank Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFreeOfPositiveDefiniteFormBoundedRankStatement.lean

import Mathlib
import Definitions.hex_b0.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeOfPositiveDefiniteFormBoundedRank
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory



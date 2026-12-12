-- Prove2me | Definitions.hex_b0.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeOfPositiveDefiniteFormBoundedRank
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeOfPositiveDefiniteFormBoundedRank
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:55:38.938293+00:00
-- url     : https://prove2.me/theorems/b0d3bbf4-cc7c-59e0-88fa-91dfba9c5102
-- title:
--   Finite Free Of Positive Definite Form Bounded Rank
-- statement:
--   Definitions and structural lemmas for Finite Free Of Positive Definite Form Bounded Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFreeOfPositiveDefiniteFormBoundedRank.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdCoordsOfDefiniteParallelogramForm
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
namespace GlobalTheory
end GlobalTheory



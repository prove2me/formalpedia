-- Prove2me | Definitions.hex_76.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsFixedFrobeniusPower
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsFixedFrobeniusPower
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:57:44.993643+00:00
-- url     : https://prove2.me/theorems/76a8be20-8fda-5dab-9681-e3741b2d9216
-- title:
--   Finite Points Fixed Frobenius Power
-- statement:
--   Definitions and structural lemmas for Finite Points Fixed Frobenius Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePointsFixedFrobeniusPower.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_06.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetFixingPointLocallyFiniteType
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AV.GalPow
end GlobalTheory.AV.GalPow



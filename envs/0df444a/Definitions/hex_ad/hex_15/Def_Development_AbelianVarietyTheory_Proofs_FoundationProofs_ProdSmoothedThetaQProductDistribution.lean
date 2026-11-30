-- Prove2me | Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdSmoothedThetaQProductDistribution
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdSmoothedThetaQProductDistribution
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:28:55.455036+00:00
-- url     : https://prove2.me/theorems/ad15aa6e-aba0-44f1-b4e9-7ac45cf4740d
-- title:
--   Prod Smoothed Theta QProduct Distribution
-- statement:
--   Definitions and structural lemmas for Prod Smoothed Theta QProduct Distribution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdSmoothedThetaQProductDistribution.lean

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
noncomputable section
namespace GlobalTheory.Sieg.Distr
open Filter Topology Finset
def E (q u : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ n * u)
def T (q u : ℂ) : ℂ := E q u * E q (q * u⁻¹)
end GlobalTheory.Sieg.Distr



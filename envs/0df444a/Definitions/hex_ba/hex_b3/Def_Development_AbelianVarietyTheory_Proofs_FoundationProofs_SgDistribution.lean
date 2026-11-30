-- Prove2me | Definitions.hex_ba.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SgDistribution
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SgDistribution
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:45.822336+00:00
-- url     : https://prove2.me/theorems/bab3cafc-9d51-5f07-8bf4-ea1f8c8d26e5
-- title:
--   Sg Distribution
-- statement:
--   Definitions and structural lemmas for Sg Distribution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SgDistribution.lean

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_24.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedThetaQProductDistributionRelationStatement
import Definitions.hex_8d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdSmoothedThetaQProductDistributionStatement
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
namespace GlobalTheory.SiegDist
end GlobalTheory.SiegDist



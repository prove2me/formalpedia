-- Prove2me | Definitions.hex_cc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedThetaQProductModularSTransform
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedThetaQProductModularSTransform
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:43:59.916315+00:00
-- url     : https://prove2.me/theorems/ccd3fd7a-6636-4f82-95ab-1d76ac47d3c2
-- title:
--   Smoothed Theta QProduct Modular STransform
-- statement:
--   Definitions and structural lemmas for Smoothed Theta QProduct Modular STransform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedThetaQProductModularSTransform.lean

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_50.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaProductSiegelModularSTransformStatement
import Definitions.hex_da.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedThetaQProductEqOddThetaProductQuotientStatement
import Definitions.hex_7c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaProductSiegelEqZeroIffLatticeStatement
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
namespace GlobalTheory
open GlobalTheory.Sieg
end GlobalTheory



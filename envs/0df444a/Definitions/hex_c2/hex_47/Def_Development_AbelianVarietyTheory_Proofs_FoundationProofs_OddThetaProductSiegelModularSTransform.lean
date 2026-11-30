-- Prove2me | Definitions.hex_c2.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaProductSiegelModularSTransform
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaProductSiegelModularSTransform
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:12:14.595375+00:00
-- url     : https://prove2.me/theorems/c247bb69-7257-42fd-817d-88924ff17466
-- title:
--   Odd Theta Product Siegel Modular STransform
-- statement:
--   Definitions and structural lemmas for Odd Theta Product Siegel Modular STransform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OddThetaProductSiegelModularSTransform.lean

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_80.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JacobiTripleProductTwoVariableTheta
import Definitions.hex_f2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasDerivAtOddJacobiThetaZeroEtaCube
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
open UpperHalfPlane hiding I
open scoped Real MatrixGroups
noncomputable section
namespace GlobalTheory.Sieg.ThInv
open GlobalTheory.ThetaWeberRoad GlobalTheory.ThetaWeberRoad.OddDeriv
end GlobalTheory.Sieg.ThInv



-- Prove2me | Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:30:44.433317+00:00
-- url     : https://prove2.me/theorems/9acda578-6551-4ae5-9358-aa606c34fb25
-- title:
--   Siegel Function Holomorphic
-- statement:
--   Definitions and structural lemmas for Siegel Function Holomorphic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelFunctionHolomorphic.lean

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model
namespace GlobalTheory.Sieg.Hol
def geomProd (q a : ℂ) : ℂ := ∏' m : ℕ, (1 - q ^ (m + 1) * a)
end GlobalTheory.Sieg.Hol
namespace GlobalTheory.Sieg
open Hol
end GlobalTheory.Sieg



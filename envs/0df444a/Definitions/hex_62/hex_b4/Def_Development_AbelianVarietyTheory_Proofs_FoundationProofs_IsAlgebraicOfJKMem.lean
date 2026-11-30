-- Prove2me | Definitions.hex_62.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgebraicOfJKMem
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgebraicOfJKMem
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T16:04:28.229981+00:00
-- url     : https://prove2.me/theorems/62b48427-383f-5523-846e-bdb4e1453025
-- title:
--   Is Algebraic Of JKMem
-- statement:
--   Definitions and structural lemmas for Is Algebraic Of JKMem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAlgebraicOfJKMem.lean

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open Polynomial
namespace GlobalTheory.K4.LevNormal
open GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
end GlobalTheory.K4.LevNormal



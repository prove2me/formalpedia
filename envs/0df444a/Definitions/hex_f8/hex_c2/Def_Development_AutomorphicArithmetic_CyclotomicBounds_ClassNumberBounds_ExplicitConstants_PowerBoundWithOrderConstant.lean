-- Prove2me | Definitions.hex_f8.hex_c2.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_ExplicitConstants_PowerBoundWithOrderConstant
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_ExplicitConstants_PowerBoundWithOrderConstant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:16:56.68365+00:00
-- url     : https://prove2.me/theorems/f8c23994-2a2f-5724-b8f7-5b48c273e845
-- title:
--   Power Bound With Order Constant
-- statement:
--   Definitions and structural lemmas for Power Bound With Order Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/ExplicitConstants/PowerBoundWithOrderConstant.lean

import Definitions.hex_a8.hex_ab.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_ExplicitConstants_UniformIffAboveThreshold
import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Set Real
namespace KStar.Consta.Params
variable (P : Params)
noncomputable def L1 (k x : ℝ) (p : ℕ) : ℕ := ⌈Real.logb p ((k * x ^ Aexp) ^ 4)⌉₊
noncomputable def L2 (k x : ℝ) (S : Set ℕ) : ℕ := 2 * sSup (L1 k x '' S)
noncomputable def CT (o : ℕ) : ℝ := 2 * o * ((2 : ℝ) ^ P.Lbar + 2)
end KStar.Consta.Params



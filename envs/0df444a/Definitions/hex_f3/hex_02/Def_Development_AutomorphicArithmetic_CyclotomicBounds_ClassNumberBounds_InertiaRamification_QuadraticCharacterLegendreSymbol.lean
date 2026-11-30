-- Prove2me | Definitions.hex_f3.hex_02.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_QuadraticCharacterLegendreSymbol
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_QuadraticCharacterLegendreSymbol
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:33:16.316446+00:00
-- url     : https://prove2.me/theorems/f3021600-64c8-5881-98ba-c4cf6443a1b7
-- title:
--   Quadratic Character Legendre Symbol
-- statement:
--   Definitions and structural lemmas for Quadratic Character Legendre Symbol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/QuadraticCharacterLegendreSymbol.lean

import Definitions.hex_90.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDvd
import Definitions.hex_01.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Average
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N]
noncomputable def quadC (d : ℕ) [Fact d.Prime] : DirichletCharacter ℂ d :=
  (quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)
end KStar.Ram



-- Prove2me | Definitions.hex_5d.hex_b8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_OddRad
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_OddRad
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T12:53:20.755454+00:00
-- url     : https://prove2.me/theorems/5db8fd34-51b2-5939-91d4-9f7b752f2a10
-- title:
--   Odd Rad
-- statement:
--   Definitions and structural lemmas for Odd Rad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/OddRad.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.Choice
def oddRad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.erase 2, p
def modP (q : ℕ) : ℕ := oddRad (q * q.totient)
def hostP (S : Finset ℕ) : ℕ := oddRad (∏ l ∈ S, l * (l - 1))
example : oddRad 90 = 15 := by
  have : (90 : ℕ).primeFactors = {2, 3, 5} := by simp [Nat.primeFactors]
  rw [oddRad, this]; decide
end KStar.Choice



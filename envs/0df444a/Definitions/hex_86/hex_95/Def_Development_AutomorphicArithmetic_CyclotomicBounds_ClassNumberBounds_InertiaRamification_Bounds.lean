-- Prove2me | Definitions.hex_86.hex_95.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Bounds
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Bounds
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:26:15.67314+00:00
-- url     : https://prove2.me/theorems/8695915d-194f-4e14-ba7a-0a841aa132d1
-- title:
--   Bounds
-- statement:
--   Definitions and structural lemmas for Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/Bounds.lean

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
section PrimePower
variable {l v : ℕ} [hl : Fact l.Prime]
instance bounds_neZero : NeZero (l ^ v) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
def boundsSub (m d : ℕ) [NeZero m] : Subgroup (DirichletCharacter ℂ m) where
  carrier := {θ | θ.conductor ∣ d}
  mul_mem' {a b} ha hb := (conductor_mul_dvd_lcm_conductor a b).trans (Nat.lcm_dvd ha hb)
  one_mem' := by simp [conductor_one]
  inv_mem' {a} ha := by simpa [conductor_inv] using ha
end PrimePower
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]
end KStar.Ram



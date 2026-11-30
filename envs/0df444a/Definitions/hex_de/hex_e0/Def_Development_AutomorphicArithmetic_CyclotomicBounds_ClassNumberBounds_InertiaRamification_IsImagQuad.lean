-- Prove2me | Definitions.hex_de.hex_e0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_IsImagQuad
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_IsImagQuad
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:03:03.322133+00:00
-- url     : https://prove2.me/theorems/dee048a9-ae31-56e1-b254-b84b8b39a6fb
-- title:
--   Is Imag Quad
-- statement:
--   Definitions and structural lemmas for Is Imag Quad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/IsImagQuad.lean

import Definitions.hex_77.hex_a0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_LogRootDiscChar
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
variable {N : ℕ}
noncomputable def resDeg [NeZero N] (l : ℕ) [Fact l.Prime]
    (X : Subgroup (DirichletCharacter ℂ N)) : ℕ :=
  (inertiaUnits N l ⊔ charKer X).relIndex (decompUnits N l ⊔ charKer X)
noncomputable def numPlaces [NeZero N] (l : ℕ) [Fact l.Prime]
    (X : Subgroup (DirichletCharacter ℂ N)) : ℕ :=
  (decompUnits N l ⊔ charKer X).index
noncomputable def condDvd (N m : ℕ) : Subgroup (DirichletCharacter ℂ N) :=
  annihilator ℂ ((ZMod.unitsMap (Nat.gcd_dvd_left N m)).ker : Set (ZMod N)ˣ)
def IsImagQuad (ψ : DirichletCharacter ℂ N) (d : ℕ) : Prop :=
  ψ ^ 2 = 1 ∧ ψ.Odd ∧ ψ.conductor = d
noncomputable def hostChars (n : ℕ) (ch ps χ : DirichletCharacter ℂ N) :
    Subgroup (DirichletCharacter ℂ N) :=
  Subgroup.closure {ch, ps} ⊔ (evenPart (condDvd N (4 * n)) ⊔ Subgroup.zpowers χ)
def HostData (n d q₁ : ℕ) (ch ps χ : DirichletCharacter ℂ N) : Prop :=
  (∃ e, 2 ≤ e ∧ n = 2 ^ e) ∧ 4 * n ∣ N ∧ d.Prime ∧ d % 16 = 7 ∧ q₁.Prime ∧ q₁ % 8 = 3 ∧
    IsImagQuad ch d ∧ IsImagQuad ps q₁ ∧ ¬ d ∣ χ.conductor ∧ ¬ q₁ ∣ χ.conductor
end KStar.Ram



-- Prove2me | Definitions.hex_1b.hex_86.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ExistsHostDataWild
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ExistsHostDataWild
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:43:13.747865+00:00
-- url     : https://prove2.me/theorems/1b86937e-a2a9-5d6a-b98c-73d2aeed0094
-- title:
--   Exists Host Data Wild
-- statement:
--   Definitions and structural lemmas for Exists Host Data Wild, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/ExistsHostDataWild.lean

import Definitions.hex_f3.hex_02.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_QuadraticCharacterLegendreSymbol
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
noncomputable def realCycSup (n : ℕ) (Y : Subgroup (DirichletCharacter ℂ N)) :
    Subgroup (DirichletCharacter ℂ N) :=
  evenPart (condDvd N (4 * n)) ⊔ Y
noncomputable def hostCharsOf (n : ℕ) (ch ps : DirichletCharacter ℂ N)
    (Y : Subgroup (DirichletCharacter ℂ N)) : Subgroup (DirichletCharacter ℂ N) :=
  Subgroup.closure {ch, ps} ⊔ realCycSup n Y
def HostDataOf (n d q₁ : ℕ) (ch ps : DirichletCharacter ℂ N)
    (Y : Subgroup (DirichletCharacter ℂ N)) : Prop :=
  (∃ e, 2 ≤ e ∧ n = 2 ^ e) ∧ 4 * n ∣ N ∧ d.Prime ∧ d % 16 = 7 ∧ q₁.Prime ∧ q₁ % 8 = 3 ∧
    IsImagQuad ch d ∧ IsImagQuad ps q₁ ∧ ∀ ψ ∈ Y, ¬ d ∣ ψ.conductor ∧ ¬ q₁ ∣ ψ.conductor
end KStar.Ram



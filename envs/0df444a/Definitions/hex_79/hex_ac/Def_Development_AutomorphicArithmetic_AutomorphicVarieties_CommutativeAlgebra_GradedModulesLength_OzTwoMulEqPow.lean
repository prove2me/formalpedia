-- Prove2me | Definitions.hex_79.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_OzTwoMulEqPow
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_OzTwoMulEqPow
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:27:39.721236+00:00
-- url     : https://prove2.me/theorems/79acff7c-91df-4f4a-a355-933271e7ba4b
-- title:
--   Oz Two Mul Eq Pow
-- statement:
--   Definitions and structural lemmas for Oz Two Mul Eq Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/OzTwoMulEqPow.lean

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
section SlopeTestRemainingChoices
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜]
def dec (ε j : ℤ) : Submodule O A where
  carrier := {f | f ∈ 𝒜 j ∧ (1 ≤ ε * j → f ∈ 𝒜 ε * 𝒜 (j - ε) ⊔ 𝒜 (2 * ε) * 𝒜 (j - 2 * ε)) ∧
    (2 ≤ ε * j → f ∈ 𝒜 (2 * ε) * 𝒜 (j - 2 * ε))}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun h => add_mem (ha.2.1 h) (hb.2.1 h), fun h => add_mem (ha.2.2 h) (hb.2.2 h)⟩
  zero_mem' := ⟨zero_mem _, fun _ => zero_mem _, fun _ => zero_mem _⟩
  smul_mem' c _ ha := ⟨Submodule.smul_mem _ c ha.1, fun h => Submodule.smul_mem _ c (ha.2.1 h),
    fun h => Submodule.smul_mem _ c (ha.2.2 h)⟩
end SlopeTestRemainingChoices



-- Prove2me | Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:41:51.287857+00:00
-- url     : https://prove2.me/theorems/57964a6a-88d3-4ab2-b198-e41d964a6264
-- title:
--   Rel Alg
-- statement:
--   Definitions and structural lemmas for Rel Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
namespace UpperTheory.V.UnitaryThreeInertia.Rel
def Tr {O : Type} (σ : Type) [CommRing O] (a : Ideal O) (N : ℕ) : Ideal (MvPowerSeries σ O) where
  carrier := {f | ∀ n, coeff n f ∈ a ^ (N - Finsupp.degree n)}
  add_mem' ha hb n := by rw [map_add]; exact add_mem (ha n) (hb n)
  zero_mem' n := by simp
  smul_mem' g f hf n := by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right ?_ (hf p.2))
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, map_add]
    omega
section Fin
variable {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] [IsCO O A]
  (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜]
def Kj (J : Ideal A) (j : ℤ) : Ideal A := maximalIdeal A * J ⊔ Ideal.span {x | x ∈ J ∧ ∃ i, i ≠ j ∧ x ∈ 𝒜 i}
end Fin
end UpperTheory.V.UnitaryThreeInertia.Rel



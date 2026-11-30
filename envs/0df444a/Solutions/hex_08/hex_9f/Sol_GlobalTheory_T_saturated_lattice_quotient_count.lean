-- Prove2me | solution 1 for GlobalTheory.T.saturated_lattice_quotient_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:43:04.367886+00:00
-- url     : https://prove2.me/submissions/a3f3ebdf-679b-4957-a3bb-19038591ea99

import Mathlib
import Definitions.hex_e1.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SaturatedLatticeQuotientCount
import Mathlib
import Definitions.hex_06.hex_97.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SaturatedLatticeQuotientCountStatement
import Theorems.hex_4d.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_mem_of_forall_card_mul_eq_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (B : LinearMap.BilinForm ℤ Λ), Function.Bijective B → (∀ x, B x x = 0) → ∀ W : Submodule ℤ Λ, (∀ (k : ℤ) x, k ≠ 0 → k • x ∈ W → x ∈ W) → (∀ N : ℕ, 0 < N → ∃ T : Set (W ⧸ LinearMap.range ((N : ℤ) • (LinearMap.id : W →ₗ[ℤ] W))), Nat.card (W ⧸ LinearMap.range ((N : ℤ) • (LinearMap.id : W →ₗ[ℤ] W))) * Nat.card T = N ^ Module.finrank ℤ Λ ∧ ∀ x y : W, Submodule.Quotient.mk x ∈ T → (N : ℤ) ∣ B x y) → ∀ x, (∀ y ∈ W, B x y = 0) → x ∈ W := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.mem_of_forall_card_mul_eq_pow | exact GlobalTheory.CompanionTheory.Ar.Flat.mem_of_forall_card_mul_eq_pow | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.mem_of_forall_card_mul_eq_pow <;> assumption)
end _root_.GlobalTheory.T

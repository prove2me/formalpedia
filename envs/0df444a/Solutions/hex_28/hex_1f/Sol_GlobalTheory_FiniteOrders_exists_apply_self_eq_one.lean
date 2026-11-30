-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.exists_apply_self_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:42:18.558658+00:00
-- url     : https://prove2.me/submissions/48ca26df-57b8-4575-905b-432c2e813b8d

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
import Theorems.hex_90.hex_8c.Thm_GlobalTheory_FiniteOrders_exists_mul_star_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {K : Type*} [Field K] [StarRing K]
variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₗ[K] V →ₗ⋆[K] K}
namespace GlobalTheory.FiniteOrders
theorem _root_.solution [Finite K] (hs : ∃ a : K, star a ≠ a)
    (hh : ∀ x y, h y x = star (h x y)) {x y : V} (hxy : h x y ≠ 0) : ∃ v, h v v = 1 := by
  have key : ∃ v, h v v ≠ 0 := by
    by_contra hne
    push Not at hne
    have htr : ∀ b : K, b + star b = 0 := by
      intro b
      have h1 := hne ((b / h x y) • x + y)
      simp only [map_add, map_smul, LinearMap.map_smulₛₗ, LinearMap.add_apply,
        LinearMap.smul_apply, hne, smul_eq_mul, starRingEnd_apply, hh x y, mul_zero, zero_add,
        add_zero, ← star_mul', div_mul_cancel₀ _ hxy] at h1
      linear_combination h1
    obtain ⟨a, ha⟩ := hs
    have h1 := htr 1
    rw [star_one] at h1
    exact ha (by linear_combination htr a - a * h1)
  obtain ⟨v, hv⟩ := key
  obtain ⟨t, ht⟩ := exists_mul_star_eq hs (c := (h v v)⁻¹) (by rw [star_inv₀, ← hh])
  refine ⟨t • v, ?_⟩
  simp only [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply]
  have := mul_inv_cancel₀ hv
  linear_combination (h v v) * ht + this
end GlobalTheory.FiniteOrders

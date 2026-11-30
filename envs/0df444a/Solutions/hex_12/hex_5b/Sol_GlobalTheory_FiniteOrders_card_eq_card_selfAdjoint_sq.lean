-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.card_eq_card_selfAdjoint_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:42:15.526633+00:00
-- url     : https://prove2.me/submissions/ddf0d104-3c8a-4b5d-b861-79333c61e819

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne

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
namespace GlobalTheory.FiniteOrders
theorem _root_.solution (hs : ∃ a : K, star a ≠ a) :
    Nat.card K = Nat.card (selfAdjoint K) ^ 2 := by
  obtain ⟨a, ha⟩ := hs
  have hd : a - star a ≠ 0 := sub_ne_zero.2 ha.symm
  have hd' : star a - a ≠ 0 := sub_ne_zero.2 ha
  rw [sq, ← Nat.card_prod]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun p : selfAdjoint K × selfAdjoint K => (p.1 : K) + p.2 * a) ⟨?_, ?_⟩)
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only at h
    have h2 := congrArg star h
    simp only [star_add, star_mul', selfAdjoint.star_val_eq] at h2
    have hy : ((y : K) - y') * (a - star a) = 0 := by linear_combination h - h2
    have hy' : (y : K) = y' := sub_eq_zero.1 ((mul_eq_zero.1 hy).resolve_right hd)
    have hx : (x : K) = x' := by rw [hy'] at h; exact add_right_cancel h
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy')
  · intro z
    have hy : star ((z - star z) / (a - star a)) = (z - star z) / (a - star a) := by
      rw [star_div₀, star_sub, star_sub, star_star, star_star]
      field_simp
      ring
    refine ⟨(⟨z - (z - star z) / (a - star a) * a, ?_⟩, ⟨(z - star z) / (a - star a), hy⟩), by simp⟩
    rw [selfAdjoint.mem_iff, star_sub, star_mul', hy]
    field_simp
    ring
end GlobalTheory.FiniteOrders

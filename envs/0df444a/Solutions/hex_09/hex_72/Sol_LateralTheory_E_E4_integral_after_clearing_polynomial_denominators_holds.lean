-- Prove2me | solution 1 for LateralTheory.E.E4.integral_after_clearing_polynomial_denominators_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:45:24.080158+00:00
-- url     : https://prove2.me/submissions/b299df7f-b772-4e45-9646-af7ee78fdc93

import Definitions.hex_cf.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfHomPf
import Definitions.hex_c8.hex_78.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfLocalPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial
namespace LateralTheory.E.E4
theorem _root_.solution : LeafClearDen := by
  intro k L _ _ _ s hs x d a b hb heq
  have hne : ∀ p : Polynomial k, p ≠ 0 → aeval s p ≠ 0 := fun p hp h0 => hp ((transcendental_iff.mp hs) p h0)
  have hb0 : ∀ i, b i ≠ 0 := fun i h => hb i (by simp [h])
  set h := ∏ i ∈ Finset.range d, b i with hh
  have he : h.eval 0 ≠ 0 := by
    rw [hh, Polynomial.eval_prod]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => hb i)
  refine ⟨h, he, ?_⟩
  set A := Algebra.adjoin k {s, (aeval s h)⁻¹}
  have hpol : ∀ p : Polynomial k, aeval s p ∈ A := fun p =>
    Algebra.adjoin_mono (by intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact Or.inl rfl)
      (Polynomial.aeval_mem_adjoin_singleton k s)
  have hinv : (aeval s h)⁻¹ ∈ A := Algebra.subset_adjoin (Or.inr rfl)
  have hmem : ∀ i ∈ Finset.range d, aeval s (a i) / aeval s (b i) ∈ A := by
    intro i hi
    have hsplit : h = b i * ∏ j ∈ (Finset.range d).erase i, b j := (Finset.mul_prod_erase _ _ hi).symm
    have hr : aeval s (∏ j ∈ (Finset.range d).erase i, b j) ≠ 0 :=
      hne _ (Finset.prod_ne_zero_iff.mpr (fun j _ => hb0 j))
    have hbi : aeval s (b i) ≠ 0 := hne _ (hb0 i)
    have : aeval s (a i) / aeval s (b i) =
        aeval s (a i * ∏ j ∈ (Finset.range d).erase i, b j) * (aeval s h)⁻¹ := by
      rw [hsplit, map_mul, map_mul]; field_simp
    rw [this]; exact A.mul_mem (hpol _) hinv
  let c : ℕ → A := fun i => if hi : i ∈ Finset.range d then ⟨_, hmem i hi⟩ else 0
  have hdeg : (∑ i ∈ Finset.range d, C (c i) * X ^ i : A[X]).degree < (d : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast Finset.mem_range.mp hi)
  refine ⟨(X ^ d + ∑ i ∈ Finset.range d, C (c i) * X ^ i : A[X]), monic_X_pow_add hdeg, ?_⟩
  rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
  rw [← heq]
  congr 1
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i < d := Finset.mem_range.mp hi
  rw [eval₂_mul, eval₂_C, eval₂_X_pow]
  congr 1
  simp only [c, Finset.mem_range, hi', dif_pos]
  rfl
end LateralTheory.E.E4

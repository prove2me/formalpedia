-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.csq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:30:58.091463+00:00
-- url     : https://prove2.me/submissions/465909ea-5de9-4303-8cef-c2c8369f81b4

import Mathlib
import Definitions.hex_1b.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_ReNonnegPsd
import Theorems.hex_5c.hex_a4.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_BasicAux_herm_re_swap
import Theorems.hex_a7.hex_76.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_BasicAux_expand
import Theorems.hex_35.hex_f6.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_BasicAux_re_nonneg_psd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix
open scoped ComplexOrder
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
set_option linter.unusedSectionVars false
variable {n : Type} [Fintype n] [DecidableEq n]
private theorem hermitian_form_add_real_smul_expand (M : Matrix n n ℂ) (hM : M.IsHermitian) (u v : n → ℂ) (s : ℝ) :
    (star (u + (s:ℂ) • v) ⬝ᵥ (M *ᵥ (u + (s:ℂ) • v))).re =
      (star u ⬝ᵥ (M *ᵥ u)).re + 2 * s * (star u ⬝ᵥ (M *ᵥ v)).re + s ^ 2 * (star v ⬝ᵥ (M *ᵥ v)).re := by
  have hs : star (s:ℂ) = s := by simp
  rw [expand, hs, ← Complex.ofReal_mul]
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  rw [herm_re_swap M hM u v]
  ring
private theorem re_inner_sq_le_sq_mul_of_hermitian_form_bound (A H : Matrix n n ℂ) (hA : A.IsHermitian) (hH : H.IsHermitian) (δ : ℝ)
    (hb : ∀ x : n → ℂ, |(star x ⬝ᵥ (A *ᵥ x)).re| ≤ δ * (star x ⬝ᵥ (H *ᵥ x)).re) (u v : n → ℂ) :
    ((star u ⬝ᵥ (A *ᵥ v)).re) ^ 2 ≤ δ ^ 2 * (star u ⬝ᵥ (H *ᵥ u)).re * (star v ⬝ᵥ (H *ᵥ v)).re := by
  have hq : ∀ t : ℝ, 0 ≤ (δ * (star v ⬝ᵥ (H *ᵥ v)).re) * (t * t) + (-2 * (star u ⬝ᵥ (A *ᵥ v)).re) * t
      + δ * (star u ⬝ᵥ (H *ᵥ u)).re := by
    intro t
    have b1 := hb (u + (t:ℂ) • v)
    have b2 := hb (u + ((-t:ℝ):ℂ) • v)
    rw [hermitian_form_add_real_smul_expand A hA, hermitian_form_add_real_smul_expand H hH] at b1
    rw [hermitian_form_add_real_smul_expand A hA, hermitian_form_add_real_smul_expand H hH] at b2
    have c1 := (abs_le.mp b1).2
    have c2 := (abs_le.mp b2).1
    nlinarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith
end PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
end

set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
set_option linter.unusedSectionVars false
variable {n : Type} [Fintype n] [DecidableEq n]
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
theorem _root_.solution (A H : Matrix n n ℂ) (hA : A.IsHermitian) (hH : H.PosSemidef) (δ : ℝ) (hδ : 0 ≤ δ)
    (hb : ∀ x : n → ℂ, |(star x ⬝ᵥ (A *ᵥ x)).re| ≤ δ * (star x ⬝ᵥ (H *ᵥ x)).re) (u v : n → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ v)‖ ^ 2 ≤ δ ^ 2 * (star u ⬝ᵥ (H *ᵥ u)).re * (star v ⬝ᵥ (H *ᵥ v)).re := by
  have hH' := hH.isHermitian
  set c := star u ⬝ᵥ (A *ᵥ v) with hc
  have hu := re_nonneg_psd hH u
  have hv := re_nonneg_psd hH v
  have h := re_inner_sq_le_sq_mul_of_hermitian_form_bound A H hA hH' δ hb u (star c • v)
  have e1 : star u ⬝ᵥ (A *ᵥ (star c • v)) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← hc, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    rfl
  have e2 : star (star c • v) ⬝ᵥ (H *ᵥ (star c • v)) = ((‖c‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (H *ᵥ v)) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, star_star, smul_eq_mul, smul_eq_mul,
      Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    rw [Complex.star_def]
    ring
  rw [e1, e2, Complex.ofReal_re, Complex.re_ofReal_mul] at h
  have hn : 0 ≤ ‖c‖ ^ 2 := sq_nonneg _
  rcases hn.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hu) hv
  · exact le_of_mul_le_mul_left (by nlinarith [h]) hpos
end PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux

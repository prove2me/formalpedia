-- Prove2me | solution 1 for GlobalTheory.StarNormBound.trace_conj_mul_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:35:02.933021+00:00
-- url     : https://prove2.me/submissions/6a9e87d7-0ade-45cb-94a6-4e6882c7be96

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField
open GlobalTheory
open GlobalTheory.StarNormBound
variable {E : Type} [Field E] [NumberField E] (σ : E ≃ₐ[ℚ] E)
namespace GlobalTheory.StarNormBound
theorem _root_.solution [IsCMField E] (x : E) (hx : x ≠ 0) :
    0 < Algebra.trace ℚ E (IsCMField.complexConj E x * x) := by
  set t := Algebra.trace ℚ E (IsCMField.complexConj E x * x) with ht
  have h := trace_eq_sum_embeddings (K := ℚ) (L := E) (E := ℂ) (x := IsCMField.complexConj E x * x)
  rw [← ht, eq_ratCast] at h
  have hre := congrArg Complex.re h
  rw [Complex.ratCast_re, Complex.re_sum] at hre
  have hpos : (0 : ℝ) < (t : ℝ) := by
    rw [hre]
    have : Nonempty (E →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
    refine Finset.sum_pos (fun τ _ => ?_) Finset.univ_nonempty
    have hc : τ (IsCMField.complexConj E x) = (starRingEnd ℂ) (τ x) :=
      IsCMField.complexEmbedding_complexConj E (τ : E →+* ℂ) x
    rw [map_mul, hc, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hne : τ x ≠ 0 := (map_ne_zero τ).mpr hx
    have h0 := Complex.normSq_pos.mpr hne
    rw [Complex.normSq_apply] at h0
    linarith
  exact_mod_cast hpos
end GlobalTheory.StarNormBound

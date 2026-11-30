-- Prove2me | solution 1 for GlobalTheory.span_psum_eq_span_esymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:36:57.65937+00:00
-- url     : https://prove2.me/submissions/a661c115-9f73-4a81-b783-71c5ac6a88dc

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_6b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanPsumEqSpanEsymm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (N : ℕ) :
    Ideal.span ((fun k => psum (Fin N) ℝ k) '' Set.Icc 1 N) =
      Ideal.span ((fun k => esymm (Fin N) ℝ k) '' Set.Icc 1 N) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨k, ⟨hk1, hkN⟩, rfl⟩
    have he : ∀ j, 1 ≤ j → j ≤ N → esymm (Fin N) ℝ j ∈
        Ideal.span ((fun k => esymm (Fin N) ℝ k) '' Set.Icc 1 N) :=
      fun j h1 h2 => Ideal.subset_span ⟨j, ⟨h1, h2⟩, rfl⟩
    show psum (Fin N) ℝ k ∈ Ideal.span _
    rw [psum_eq_mul_esymm_sub_sum (Fin N) ℝ k hk1]
    refine Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (he k hk1 hkN)) ?_
    refine Ideal.sum_mem _ fun a ha => ?_
    rw [Finset.mem_filter, Set.mem_Ioo] at ha
    exact Ideal.mul_mem_right _ _
      (Ideal.mul_mem_left _ _ (he a.1 ha.2.1 (ha.2.2.le.trans hkN)))
  · rw [Ideal.span_le]
    rintro _ ⟨k, ⟨hk1, hkN⟩, rfl⟩
    have hp : ∀ j, 1 ≤ j → j ≤ N → psum (Fin N) ℝ j ∈
        Ideal.span ((fun k => psum (Fin N) ℝ k) '' Set.Icc 1 N) :=
      fun j h1 h2 => Ideal.subset_span ⟨j, ⟨h1, h2⟩, rfl⟩
    have h : (k : MvPolynomial (Fin N) ℝ) * esymm (Fin N) ℝ k ∈
        Ideal.span ((fun k => psum (Fin N) ℝ k) '' Set.Icc 1 N) := by
      rw [mul_esymm_eq_sum (Fin N) ℝ k]
      refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun a ha => ?_)
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
      exact Ideal.mul_mem_left _ _ (hp a.2 (by omega) (by omega))
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have h2 := Ideal.mul_mem_left _ (C (k : ℝ)⁻¹) h
    show esymm (Fin N) ℝ k ∈ Ideal.span _
    rwa [← mul_assoc, ← map_natCast (C : ℝ →+* MvPolynomial (Fin N) ℝ) k, ← map_mul,
      inv_mul_cancel₀ hk, map_one, one_mul] at h2
end GlobalTheory

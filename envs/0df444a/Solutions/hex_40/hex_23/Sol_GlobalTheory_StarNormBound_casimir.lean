-- Prove2me | solution 1 for GlobalTheory.StarNormBound.casimir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:33:35.498863+00:00
-- url     : https://prove2.me/submissions/dd4ff91e-0ef6-4a1b-9b97-24634f5fb6d7

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℚ E)
    (ho : ∀ i j, i ≠ j → Algebra.trace ℚ E (σ (e i) * e j) = 0)
    (hd : ∀ i, Algebra.trace ℚ E (σ (e i) * e i) ≠ 0) :
    ∑ i, (Algebra.trace ℚ E (σ (e i) * e i))⁻¹ • (σ (e i) * e i) = 1 := by
  set c := ∑ i, (Algebra.trace ℚ E (σ (e i) * e i))⁻¹ • (σ (e i) * e i) with hc
  have htr : ∀ y : E, Algebra.trace ℚ E (c * y) = Algebra.trace ℚ E y := by
    intro y
    rw [Algebra.trace_eq_matrix_trace e y]
    simp only [Matrix.trace, Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
    rw [hc, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_smul, mul_assoc, mul_comm y (e i)]
    conv_lhs => rw [← e.sum_repr (e i * y)]
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single i]
    · rw [mul_smul_comm, map_smul, smul_eq_mul, smul_eq_mul]
      field_simp [hd i]
    · intro j _ hj
      rw [mul_smul_comm, map_smul, ho i j (Ne.symm hj), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  by_contra hne
  have hne' : c - 1 ≠ 0 := sub_ne_zero.mpr hne
  have h2 : Algebra.trace ℚ E ((c - 1) * (c - 1)⁻¹) = 0 := by
    rw [sub_mul, map_sub, htr, one_mul, sub_self]
  rw [mul_inv_cancel₀ hne'] at h2
  have h3 := Algebra.trace_algebraMap (R := ℚ) (S := E) 1
  rw [map_one] at h3
  rw [h3] at h2
  have h4 : (Module.finrank ℚ E : ℚ) = 0 := by simpa using h2
  exact Module.finrank_pos.ne' (by exact_mod_cast h4)
end GlobalTheory.StarNormBound

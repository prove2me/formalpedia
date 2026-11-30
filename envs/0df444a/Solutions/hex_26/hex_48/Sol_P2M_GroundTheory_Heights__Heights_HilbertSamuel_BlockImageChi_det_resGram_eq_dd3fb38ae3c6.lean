-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_det_resGram_eq_dd3fb38ae3c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:06:52.248359+00:00
-- url     : https://prove2.me/submissions/593e114d-058d-437a-af30-7302c9dfe833

import Mathlib
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_9b.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_resGram_change_16bb042bd3d1
import Theorems.hex_80.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_det_resGram_fa57c1f1818d
import Theorems.hex_55.hex_77.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_posDef_gram_14724f82f339
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_22.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_aeval_map_int
import Theorems.hex_b0.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_secFun_eq_zero_of_pts
import Theorems.hex_83.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_secFun_map_int
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
theorem _root_.solution {κ : Type} [Fintype κ] (d : HSMDatum D Ω κ) {n s : ℕ}
    {b b' : Fin s → MvPolynomial (Ix κ) ℚ} (hb : IsSecBasis d.x n b) (hb' : IsSecBasis d.x n b') :
    (resGram d n b').det = (resGram d n b).det := by
  have hT : ∀ {c c' : Fin s → MvPolynomial (Ix κ) ℚ}, IsSecBasis d.x n c → IsSecBasis d.x n c' →
      ∃ A : Matrix (Fin s) (Fin s) ℤ, resGram d n c' =
        A.map (Int.cast : ℤ → ℝ) * resGram d n c * (A.map (Int.cast : ℤ → ℝ)).transpose := by
    intro c c' hc hc'
    have hmem : ∀ k, ∃ a : Fin s → ℤ, ∑ l, a l • aeval d.x (c l) = aeval d.x (c' k) := by
      intro k
      refine (Submodule.mem_span_range_iff_exists_fun ℤ).mp ?_
      rw [hc.2.2, ← hc'.2.2]
      exact Submodule.subset_span ⟨k, rfl⟩
    choose A hA using hmem
    refine ⟨Matrix.of A, ?_⟩
    have e := ResChiIndex.resGram_change d hc.1 c' ((Matrix.of A).map (Int.cast : ℤ → ℚ)) fun k z hz => by
      choose f hf hbf using hc.1
      obtain ⟨f', hf', hbf'⟩ := hc'.1 k
      let q : MvPolynomial (Ix κ) ℤ := f' - ∑ l, C (A k l) * f l
      have hq : q.IsHomogeneous n := by
        refine hf'.sub (IsHomogeneous.sum _ _ _ fun l _ => ?_)
        simpa using (isHomogeneous_C (Ix κ) (A k l)).mul (hf l)
      have hq0 : aeval d.x q = 0 := by
        simp only [q, map_sub, map_sum, map_mul, eq_intCast]
        rw [← aeval_map_int, ← hbf', ← hA k]
        simp [zsmul_eq_mul, hbf, aeval_map_int, map_intCast]
      have h0 := secFun_eq_zero_of_pts hq hq0 hz
      rw [secFun_map_int] at h0
      simp only [Matrix.map_apply, Matrix.of_apply, Rat.cast_intCast, hbf', hbf, secFun_map_int]
      simpa [q, sub_eq_zero] using h0
    have hm : ((Matrix.of A).map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) =
        (Matrix.of A).map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp
    rw [e, hm]
  obtain ⟨A, hA⟩ := hT hb hb'
  obtain ⟨B, hB⟩ := hT hb' hb
  have hdA : (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  have hdB : (B.map (Int.cast : ℤ → ℝ)).det = (B.det : ℝ) := ((Int.castRingHom ℝ).map_det B).symm
  have d1 : (resGram d n b').det = (A.det : ℝ) ^ 2 * (resGram d n b).det := by
    rw [hA, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdA]
    ring
  have d2 : (resGram d n b).det = (B.det : ℝ) ^ 2 * (resGram d n b').det := by
    rw [hB, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdB]
    ring
  have hG : (resGram d n b).det ≠ 0 := by
    rw [ResSym.det_resGram d hb.1]
    exact (Complex.pos_iff.mp (ResSym.posDef_gram d hb).det_pos).1.ne'
  have h3 : ((A.det * B.det : ℤ) : ℝ) ^ 2 = 1 := by
    refine mul_right_cancel₀ hG ?_
    rw [one_mul]
    conv_rhs => rw [d2, d1]
    push_cast
    ring
  have h4 : A.det ^ 2 * B.det ^ 2 = 1 := by
    rw [← mul_pow]
    exact_mod_cast h3
  have h5 : (A.det : ℝ) ^ 2 = 1 := by
    exact_mod_cast Int.eq_one_of_mul_eq_one_right (sq_nonneg _) h4
  rw [d1, h5, one_mul]
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi

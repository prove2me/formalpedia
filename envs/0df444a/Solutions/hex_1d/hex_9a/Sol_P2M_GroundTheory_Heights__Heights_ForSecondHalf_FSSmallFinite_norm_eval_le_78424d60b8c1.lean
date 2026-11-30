-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_FSSmallFinite_norm_eval_le_78424d60b8c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:18:36.866978+00:00
-- url     : https://prove2.me/submissions/2af1d229-1b76-492b-9dfb-95fda9b159ba

import Mathlib
import Definitions.hex_72.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StFSSmallFinite
import Definitions.hex_99.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StSmallFormsFinite
import Definitions.hex_e7.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FSScaled
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
import Definitions.hex_fb.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PFSSmallFinite
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.ForSecondHalf.FSSmallFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.ForSecondHalf.FSSmallFinite
theorem _root_.solution (c : MRing ι) (k : ℕ) (hc : IsMultiHomog c (fun _ => k)) (z : (Σ κ, ι κ) → ℂ) :
    ‖eval z (map (Int.castRingHom ℂ) c)‖ ≤
      (∑ μ ∈ c.support, |((c.coeff μ : ℤ) : ℝ)|) * (fsH ι).h z ^ k := by
  classical
  have hH : (fsH ι).h z = ∏ κ, ‖WithLp.toLp 2 (fun i => z ⟨κ, i⟩)‖ := by
    simp [fsH, HermLine.ofMetrics, fsMetric]
  have hmon : ∀ μ ∈ c.support, ‖∏ p, z p ^ μ p‖ ≤ (fsH ι).h z ^ k := by
    intro μ hμ
    rw [hH, norm_prod, Fintype.prod_sigma, ← Finset.prod_pow]
    refine Finset.prod_le_prod (fun κ _ => Finset.prod_nonneg fun i _ => norm_nonneg _) fun κ _ => ?_
    have hk : ∑ i, μ ⟨κ, i⟩ = k := hc μ hμ κ
    rw [← hk, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have := PiLp.norm_apply_le (WithLp.toLp 2 (fun i => z ⟨κ, i⟩)) i
    rwa [PiLp.toLp_apply] at this
  rw [eval_map, eval₂_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ hμ => ?_)
  rw [norm_mul]
  have hcoef : ‖(Int.castRingHom ℂ) (c.coeff μ)‖ = |((c.coeff μ : ℤ) : ℝ)| := by
    simp [Complex.norm_intCast]
  rw [hcoef]
  exact mul_le_mul_of_nonneg_left (hmon μ hμ) (abs_nonneg _)
end GroundTheory.Heights₂.Heights.ForSecondHalf.FSSmallFinite

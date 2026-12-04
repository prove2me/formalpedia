-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.paTh_diff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:08:51.96643+00:00
-- url     : https://prove2.me/submissions/4ab8ccb8-2e44-4a55-8a67-bb659207f9e1

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_3e.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropASt
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_ad.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CardSupportLeAndSumTwoPowLe
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_ae.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PaThDiffLe
import Theorems.hex_7e.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_I2_paU_zero
import Theorems.hex_21.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paTail
import Theorems.hex_2c.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_I2_paTail
import Theorems.hex_e1.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_I2_paTh_IP
import Theorems.hex_ff.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_I2_polynomial_translate_innerProduct_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound) (Y : GT ι) {q c : ℕ} {R0 : ℝ}
    (hq : 1 ≤ q) (hR0 : 0 < R0) (hk0 : Y.ka 0 = 1)
    (hlat : ∀ γ ∈ lat Y.b, γ ≠ 0 → R0 ≤ Real.sqrt (q * Real.pi) * ‖γ‖)
    (hR : 16 * (2 * (Fintype.card ι : ℝ) + 1) ≤ R0 ^ 2)
    {F G : EuclideanSpace ℂ ι → ℂ} (hF : F ∈ paPoly c) (hG : G ∈ paPoly c) :
    ‖paIP q (paTh Y q F) G - paIP q F G‖ ≤
      (2 ^ (1 + 3 * ((Fintype.card ι : ℝ) + c) / 2) *
        ∑' γ : lat Y.b, (if (γ : EuclideanSpace ℂ ι) = 0 then 0 else
          Real.exp (-(q * Real.pi) * ‖(γ : EuclideanSpace ℂ ι)‖ ^ 2 / 16))) * paN q F * paN q G := by
  obtain ⟨hBs, -⟩ := paTail hP hA Y hq hR0 hlat hR
  have hT := paTh_IP hP hA Y hq hR0 hlat hR hF hG
  have hg := hT.update 0 0
  have hf0 : Y.ka ((0 : lat Y.b) : EuclideanSpace ℂ ι) *
      paIP q (paU q ((0 : lat Y.b) : EuclideanSpace ℂ ι) F) G = paIP q F G := by
    simp [hk0, paU_zero]
  set K : ℝ := 2 ^ (1 + 3 * ((Fintype.card ι : ℝ) + c) / 2) with hK
  set B : lat Y.b → ℝ := fun γ => if (γ : EuclideanSpace ℂ ι) = 0 then 0 else
    Real.exp (-(q * Real.pi) * ‖(γ : EuclideanSpace ℂ ι)‖ ^ 2 / 16) with hB
  set g := Function.update (fun γ : lat Y.b => Y.ka γ * paIP q (paU q γ F) G) 0 0 with hgdef
  have hbound : ∀ γ, ‖g γ‖ ≤ K * B γ * paN q F * paN q G := by
    intro γ
    by_cases h : (γ : EuclideanSpace ℂ ι) = 0
    · have h0 : γ = 0 := Subtype.ext h
      subst h0
      simp [g, B]
    · have hne : γ ≠ 0 := fun h' => h (by rw [h']; rfl)
      rw [hgdef, Function.update_of_ne hne]
      simp only [B, if_neg h]
      rw [norm_mul, Y.ka_abs γ γ.2, one_mul]
      exact polynomial_translate_innerProduct_bound hq (γ : EuclideanSpace ℂ ι) hF hG
  have hsB : Summable fun γ => K * B γ * paN q F * paN q G :=
    ((hBs.mul_left K).mul_right (paN q F)).mul_right (paN q G)
  have hsg : Summable fun γ => ‖g γ‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsB
  have heq : paIP q (paTh Y q F) G - paIP q F G = ∑' γ, g γ := by
    rw [hg.tsum_eq]
    simp only [hf0]
    ring
  rw [heq]
  calc ‖∑' γ, g γ‖ ≤ ∑' γ, ‖g γ‖ := norm_tsum_le_tsum_norm hsg
    _ ≤ ∑' γ, K * B γ * paN q F * paN q G := Summable.tsum_le_tsum hbound hsg hsB
    _ = (K * ∑' γ, B γ) * paN q F * paN q G := by
      rw [tsum_mul_right, tsum_mul_right, tsum_mul_left]
end ReciprocityTheory.ChartRestriction.G.I2

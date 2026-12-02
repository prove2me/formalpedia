-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.paTh_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:35:35.401589+00:00
-- url     : https://prove2.me/submissions/d55a09cc-d741-4c05-861e-24926dd979b5

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_3e.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropASt
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_ad.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CardSupportLeAndSumTwoPowLe
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_ae.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PaThDiffLe
import Theorems.hex_61.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paD_smul
import Theorems.hex_b9.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_I2_paD_smul
import Theorems.hex_b1.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_I2_paD_tsum
import Theorems.hex_dc.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_I2_paTh_bound
import Theorems.hex_39.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_I2_paU_contDiff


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
    (hq : 1 ≤ q) (hR0 : 0 < R0)
    (hlat : ∀ γ ∈ lat Y.b, γ ≠ 0 → R0 ≤ Real.sqrt (q * Real.pi) * ‖γ‖)
    (hR : 16 * (2 * (Fintype.card ι : ℝ) + 1) ≤ R0 ^ 2)
    {F : EuclideanSpace ℂ ι → ℂ} (hF : F ∈ paPoly c) :
    Differentiable ℂ (paTh Y q F) ∧ (∀ v, Summable (fun γ : lat Y.b => Y.ka γ * paU q γ F v)) ∧
      ∀ α : ι →₀ ℕ, HasSum (fun γ : lat Y.b => Y.ka γ * paD α (paU q γ F)) (paD α (paTh Y q F)) := by
  have hb := fun R => paTh_bound hP hA Y hq hR0 hlat hR hF R
  have hcd : ∀ γ : lat Y.b, ContDiff ℂ (⊤ : ℕ∞) (fun v => Y.ka γ * paU q γ F v) :=
    fun γ => contDiff_const.mul (paU_contDiff (γ : EuclideanSpace ℂ ι) hF)
  obtain ⟨hd, hD⟩ := paD_tsum (fun γ : lat Y.b => fun v => Y.ka γ * paU q γ F v) hcd hb
  refine ⟨hd, fun v => ?_, fun α => ?_⟩
  · obtain ⟨u, hu, hub⟩ := hb ‖v‖
    exact Summable.of_norm_bounded hu (fun γ => hub γ v le_rfl)
  · convert hD α using 1
    · funext γ
      exact (paD_smul α _ (paU_contDiff (γ : EuclideanSpace ℂ ι) hF)).symm
    · rfl
end ReciprocityTheory.ChartRestriction.G.I2

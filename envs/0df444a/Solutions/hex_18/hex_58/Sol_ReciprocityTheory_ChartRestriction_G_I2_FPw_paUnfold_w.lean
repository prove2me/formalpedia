-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.FPw.paUnfold_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:08:38.792823+00:00
-- url     : https://prove2.me/submissions/8981110a-dd45-45ca-a864-26a92f9bf90f

import Definitions.hex_a3.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_DetMEq
import Definitions.hex_ec.hex_d1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_PaThContinuous
import Theorems.hex_e9.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_thF_integrable
import Theorems.hex_59.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_unfold_pt
import Theorems.hex_4c.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_lat_countable
import Theorems.hex_b4.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_vol_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.FPw
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2.FPw
theorem _root_.solution (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound) (Y : GT ι) {q c : ℕ} {R0 : ℝ}
    (hq : 1 ≤ q) (hR0 : 0 < R0)
    (hC : ∀ γ ∈ lat Y.b, ∀ γ' ∈ lat Y.b,
      Y.ka (γ + γ') = Y.ka γ * Y.ka γ' * cexp (-(Real.pi * q * (Hf γ γ').im) * I))
    (hlat : ∀ γ ∈ lat Y.b, γ ≠ 0 → R0 ≤ Real.sqrt (q * Real.pi) * ‖γ‖)
    (hR : 16 * (2 * (Fintype.card ι : ℝ) + 1) ≤ R0 ^ 2)
    {F : EuclideanSpace ℂ ι → ℂ} (hF : F ∈ paPoly c) :
    Y.l2 q (paTh Y q F) = (paIP q (paTh Y q F) F).re := by
  have := lat_countable (ι := ι) Y.b
  obtain ⟨hfi, hfc⟩ := thF_integrable hP hA Y hq hR0 hlat hR hF
  have hfd := ZSpan.isAddFundamentalDomain Y.b (volume : Measure (EuclideanSpace ℂ ι))
  have e1 : paIP q (paTh Y q F) F = ∑' g : lat Y.b, ∫ x in ZSpan.fundamentalDomain Y.b, thF Y q F (g +ᵥ x) :=
    hfd.integral_eq_tsum'' (thF Y q F) hfi
  have hmeas : ∀ g : lat Y.b, AEStronglyMeasurable (fun x => thF Y q F (g +ᵥ x))
      (volume.restrict (ZSpan.fundamentalDomain Y.b)) := fun g => by
    simp only [Submodule.vadd_def, vadd_eq_add]
    exact (hfc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have hfin : ∑' g : lat Y.b, ∫⁻ x in ZSpan.fundamentalDomain Y.b, ‖thF Y q F (g +ᵥ x)‖ₑ ≠ ⊤ := by
    rw [← hfd.lintegral_eq_tsum'' (fun x => ‖thF Y q F x‖ₑ)]
    exact hfi.2.ne
  rw [← integral_tsum hmeas hfin] at e1
  simp_rw [unfold_pt hC F] at e1
  rw [e1, integral_complex_ofReal, Complex.ofReal_re, GT.l2, setAverage_eq, measureReal_def, vol_eq,
    ENNReal.toReal_one, inv_one, one_smul]
  rfl
end ReciprocityTheory.ChartRestriction.G.I2.FPw

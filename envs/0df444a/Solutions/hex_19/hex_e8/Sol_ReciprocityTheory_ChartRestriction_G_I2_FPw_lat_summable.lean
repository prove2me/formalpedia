-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.FPw.lat_summable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:58:04.013766+00:00
-- url     : https://prove2.me/submissions/a1025561-0773-499b-b057-3b5c3a064cce

import Definitions.hex_f5.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_HfEqInner
import Definitions.hex_a5.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_PaUContinuous
import Theorems.hex_21.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paTail
import Theorems.hex_33.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_pow_gauss_le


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
    (hlat : ∀ γ ∈ lat Y.b, γ ≠ 0 → R0 ≤ Real.sqrt (q * Real.pi) * ‖γ‖)
    (hR : 16 * (2 * (Fintype.card ι : ℝ) + 1) ≤ R0 ^ 2) :
    Summable (fun γ : lat Y.b => (1 + ‖(γ : EuclideanSpace ℂ ι)‖) ^ (2 * c) *
      Real.exp (-(q * Real.pi) * ‖(γ : EuclideanSpace ℂ ι)‖ ^ 2 / 4)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hb : (0 : ℝ) < q * Real.pi / 4 := by positivity
  obtain hT := (paTail hP hA Y hq hR0 hlat hR).1
  set K : ℝ := 2 ^ (2 * c) * (2 + (2 * c).factorial * (2 / (q * Real.pi / 4)) ^ (2 * c)) with hK
  have hind : Summable fun γ : lat Y.b => if (γ : EuclideanSpace ℂ ι) = 0 then (1 : ℝ) else 0 := by
    simpa using (hasSum_ite_eq (0 : lat Y.b) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun γ => by positivity) (fun γ => ?_) ((hT.mul_left K).add hind)
  have hle := pa_pow_gauss_le (2 * c) hb (norm_nonneg (γ : EuclideanSpace ℂ ι))
  have he : Real.exp (-(q * Real.pi / 4 / 2) * ‖(γ : EuclideanSpace ℂ ι)‖ ^ 2) ≤
      Real.exp (-(q * Real.pi) * ‖(γ : EuclideanSpace ℂ ι)‖ ^ 2 / 16) := by
    apply Real.exp_le_exp.2
    have : 0 ≤ q * Real.pi * ‖(γ : EuclideanSpace ℂ ι)‖ ^ 2 := by positivity
    linarith
  have hform : -(q * Real.pi) * ‖(γ : EuclideanSpace ℂ ι)‖ ^ 2 / 4 =
      -(q * Real.pi / 4) * ‖(γ : EuclideanSpace ℂ ι)‖ ^ 2 := by ring
  by_cases h0 : (γ : EuclideanSpace ℂ ι) = 0
  · simp [h0]
  · simp only [h0, if_false, add_zero]
    rw [hform]
    calc _ ≤ K * Real.exp (-(q * Real.pi / 4 / 2) * ‖(γ : EuclideanSpace ℂ ι)‖ ^ 2) := hle
      _ ≤ K * Real.exp (-(q * Real.pi) * ‖(γ : EuclideanSpace ℂ ι)‖ ^ 2 / 16) := by
        gcongr
end ReciprocityTheory.ChartRestriction.G.I2.FPw

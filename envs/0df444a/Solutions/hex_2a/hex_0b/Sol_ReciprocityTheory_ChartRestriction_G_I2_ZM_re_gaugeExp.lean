-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.re_gaugeExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:14:42.318137+00:00
-- url     : https://prove2.me/submissions/33b1f058-892e-49c6-8f2f-98188d5a3979

import Definitions.hex_b9.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealDirection
import Definitions.hex_c9.hex_96.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThetaSectionPointwiseNormSqEq
import Theorems.hex_86.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_self_re
import Theorems.hex_72.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_I2_Hf_self_re
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (hI : IsSplit P I) (γ v : Vsp X.dim) :
    (gaugeExp I γ v).re = 2 * Real.pi * ∑ k, (z (IR I) k γ).im * (z (IR I) k v).im +
      Real.pi * ∑ k, (z (IR I) k γ).im ^ 2 + Real.pi * (Hf (p2 (IR I) v) (p2 (IR I) γ)).re +
      Real.pi / 2 * ‖p2 (IR I) γ‖ ^ 2 := by
  rw [gaugeExp]
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_sum, Complex.im_sum, Complex.mul_im,
    Complex.div_re, Hf_self_re]
  simp only [mul_zero, zero_mul, sub_zero, mul_one, zero_add, add_zero, Complex.re_ofNat,
    Complex.im_ofNat, Complex.normSq_ofNat]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  ring_nf
end ReciprocityTheory.ChartRestriction.G.I2.ZM

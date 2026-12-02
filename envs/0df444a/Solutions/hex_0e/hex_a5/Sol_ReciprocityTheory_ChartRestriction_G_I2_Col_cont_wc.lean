-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.cont_wc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:12:23.017796+00:00
-- url     : https://prove2.me/submissions/5b3005e7-9e6e-4876-854d-d962d549b0cc

import Definitions.hex_63.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThresholdGeDimension
import Definitions.hex_d4.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousPointNormSqQuotient
import Theorems.hex_b8.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_cont_uc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
variable {β} (hβ : β ∈ (YB hI hP P.q).Sec P.q)
include hβ
omit hβ
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (c : Qc X I) : Continuous (wc X I P.q c) := by
  unfold wc
  exact Real.continuous_exp.comp (continuous_const.mul (((cont_uc _).sub continuous_const).norm.pow 2))
end ReciprocityTheory.ChartRestriction.G.I2.Col

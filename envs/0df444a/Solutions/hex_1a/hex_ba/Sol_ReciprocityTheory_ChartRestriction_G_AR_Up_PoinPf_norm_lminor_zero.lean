-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.norm_lminor_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:45:08.086726+00:00
-- url     : https://prove2.me/submissions/f55dea55-66aa-45b7-9c7f-3f1ff7b3eacd

import Definitions.hex_66.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfC
import Definitions.hex_7f.hex_89.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_MeasurableEmbeddingRotAbout
import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
import Theorems.hex_f5.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_Gw_zero
import Theorems.hex_76.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_lminor_Jd
import Theorems.hex_2d.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_abs_psgn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
theorem _root_.solution (X : Data E r) (τ : X.Ψ) (i : Fin (r + 1)) : ‖lminor (Gw X 0 τ) i‖ = 1 := by
  rw [Gw_zero, lminor_Jd, Complex.norm_real, Real.norm_eq_abs, abs_psgn]
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf

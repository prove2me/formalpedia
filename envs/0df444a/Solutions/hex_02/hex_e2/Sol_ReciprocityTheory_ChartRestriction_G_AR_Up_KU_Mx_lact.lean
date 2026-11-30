-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.KU.Mx_lact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:35:17.090612+00:00
-- url     : https://prove2.me/submissions/2ca99369-23cd-4a6e-84b3-9cc6565f1bd7

import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_92.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfC
import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_61.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfA
import Theorems.hex_3a.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_tl_mul
import Theorems.hex_e4.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_det_ne_of_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.KU
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Matrix
open scoped ENNReal ComplexOrder
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.KU
theorem _root_.solution (X : Data E r) {x0 : Frame X.Ψ r} (ho : IsOrth X x0) (γ : GL (Fin r) E) (x : Frame X.Ψ r)
    (τ : X.Ψ) : Mx X x0 (lact γ x) τ = gm X x0 γ τ * Mx X x0 x τ := by
  have hu : IsUnit (mat x0 τ).det := isUnit_iff_ne_zero.mpr (ExF.det_ne_of_orth X ho τ)
  rw [Mx, Mx, gm, ← tl_mul]
  congr 1
  rw [Matrix.mul_assoc _ (mat x0 τ), ← Matrix.mul_assoc (mat x0 τ), Matrix.mul_nonsing_inv _ hu,
    Matrix.one_mul, Matrix.mul_assoc]; rfl
end ReciprocityTheory.ChartRestriction.G.AR.Up.KU

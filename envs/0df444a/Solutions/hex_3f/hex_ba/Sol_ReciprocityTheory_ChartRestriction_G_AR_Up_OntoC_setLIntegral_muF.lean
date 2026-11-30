-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC.setLIntegral_muF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:24:11.229738+00:00
-- url     : https://prove2.me/submissions/43e59a83-153d-436a-ab53-228b33f55fa8

import Definitions.hex_7f.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfA
import Definitions.hex_e2.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfB
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Theorems.hex_d0.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoC_measurable_densF
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC
open NumberField Complex Matrix Topology Filter MeasureTheory Set ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.ChartRestriction.G.AR.Up.OntoA ReciprocityTheory.ChartRestriction.G.AR.Up.OntoB
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) (x0 : Frame X.Ψ r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC
theorem _root_.solution {U : Set (V (nd X))} (hU : MeasurableSet U) (hUO : U ⊆ OmF X x0)
    (g : V (nd X) → ℝ≥0∞) :
    ∫⁻ z in U, g z ∂muF X x0 = ∫⁻ z in U, ENNReal.ofReal (densF X x0 z) * g z := by
  unfold muF
  rw [restrict_withDensity hU, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (measurable_densF X x0) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    Measure.restrict_restrict hU, Set.inter_eq_left.mpr hUO]
  rfl
end ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC

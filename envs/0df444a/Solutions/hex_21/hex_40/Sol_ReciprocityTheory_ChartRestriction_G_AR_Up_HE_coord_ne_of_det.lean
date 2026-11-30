-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.coord_ne_of_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:01:00.666274+00:00
-- url     : https://prove2.me/submissions/4259fcd1-be9f-4bc8-bdea-f8b3ae27e579

import Definitions.hex_88.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfG
import Definitions.hex_4f.hex_a9.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ImportsAlt
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Filter Complex
open scoped ContDiff ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
theorem _root_.solution {f : V n → V n} (hn : 1 ≤ n) (hdet : (fderiv ℂ f 0).det ≠ 0) :
    ∃ k : Fin n, ¬ (fun z => f z k) =ᶠ[𝓝 0] 0 := by
  by_contra hcon
  push_neg at hcon
  have hall : ∀ᶠ z in 𝓝 (0 : V n), ∀ k : Fin n, f z k = 0 := by
    rw [Filter.eventually_all]
    intro k
    exact hcon k
  have hf0 : f =ᶠ[𝓝 0] 0 := by
    filter_upwards [hall] with z hz
    ext k
    simpa using hz k
  have hd : fderiv ℂ f 0 = 0 := by
    rw [hf0.fderiv_eq]
    simp
  apply hdet
  rw [hd]
  have hfr : Module.finrank ℂ (V n) = n := finrank_euclideanSpace_fin
  show LinearMap.det ((0 : V n →L[ℂ] V n) : V n →ₗ[ℂ] V n) = 0
  rw [ContinuousLinearMap.coe_zero, LinearMap.det_zero, hfr]
  exact zero_pow (by omega)
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE

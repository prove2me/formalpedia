-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.hgn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:33:53.090116+00:00
-- url     : https://prove2.me/submissions/27c0d68e-e0ad-4b94-8257-5e1b3d661309

import Definitions.hex_88.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfG
import Definitions.hex_4f.hex_a9.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ImportsAlt
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Theorems.hex_d5.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_ident_preconn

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
theorem _root_.solution (hU : IsOpen U) (hc : IsPreconnected U) {F : V n → ℂ} (hF : DifferentiableOn ℂ F U)
    {a : V n} (ha : a ∈ U) (hne : ¬ F =ᶠ[𝓝 a] 0) :
    ∀ W : Set (V n), IsOpen W → W ⊆ U → W.Nonempty → ∃ y ∈ W, F y ≠ 0 := by
  intro W hW hWU hWne
  by_contra hcon
  push_neg at hcon
  obtain ⟨y, hy⟩ := hWne
  have hy0 : F =ᶠ[𝓝 y] 0 := Filter.eventually_of_mem (hW.mem_nhds hy) (fun x hx => hcon x hx)
  have hall := ident_preconn hU hc hF (hWU hy) hy0
  exact hne (Filter.eventually_of_mem (hU.mem_nhds ha) (fun x hx => hall hx))
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE

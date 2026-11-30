-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivA.holo_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:30:50.415344+00:00
-- url     : https://prove2.me/submissions/e7866f47-5a84-45b3-b61d-5852ee9bddf8

import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_45.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfA
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivA
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open scoped ContDiff ENNReal
variable {n : ℕ} {U : Set (V n)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivA
theorem _root_.solution {f : V n → ℂ} (hf : DifferentiableOn ℂ f U) :
    Holo n (Subtype.val : U → V n) (fun x => f x.1) := by
  intro e he
  have hsub : e.target ⊆ U := by
    intro y hy
    rw [← chart_z_symm n Subtype.val e he y hy]
    exact (e.symm y).2
  refine (hf.mono hsub).congr (fun y hy => ?_)
  show f (e.symm y).1 = f y
  rw [chart_z_symm n Subtype.val e he y hy]
end ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivA

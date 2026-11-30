-- Prove2me | solution 1 for GlobalTheory.MeasInv.change_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:12:59.813822+00:00
-- url     : https://prove2.me/submissions/5a491db5-5853-400c-aa4a-c235a83bae46

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_10.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OmFConnPf
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_17.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfD
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_bd.hex_51.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_CovDet
import Definitions.hex_ec.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ChangeDifferentiableOn
import Theorems.hex_de.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_cell_of_rmul
import Theorems.hex_37.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_cell_rmul
import Theorems.hex_64.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_cpt_cell
import Theorems.hex_1e.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MeasInv
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
  MeasureTheory Topology ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable {x0 x1 : Frame X.Ψ r}
namespace GlobalTheory.MeasInv
theorem _root_.solution (D0 : LUData X x0) (D1 : LUData X x1) {z : V (nd X)} (hz : z ∈ overlap x0 D1) :
    D1.zOf (cpt X x0 z) ∈ overlap x1 D0 ∧ D0.zOf (cpt X x1 (D1.zOf (cpt X x0 z))) = z := by
  obtain ⟨hw, hb, he⟩ := D1.split _ hz.1 hz.2
  obtain ⟨hΔ, hzz, -⟩ := cpt_cell D0 hz.1
  have h1 : D0.Δ (cpt X x1 (D1.zOf (cpt X x0 z))) ≠ 0 := cell_of_rmul D0 hw hb (he ▸ hΔ)
  refine ⟨⟨hw, h1⟩, ?_⟩
  rw [← (cell_rmul D0 hw h1 hb).2.1, ← he, hzz]
end GlobalTheory.MeasInv

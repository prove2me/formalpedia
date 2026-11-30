-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gb_isGoodProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:51:44.179083+00:00
-- url     : https://prove2.me/submissions/a7fbcf66-dac5-4ecb-90a6-78aa05f93a48

import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_55.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStB
import Theorems.hex_88.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gbPsi_segre
import Theorems.hex_71.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gb_mcPts_eq
import Theorems.hex_1a.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_exists_proj_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory Filter Topology
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution {x : Ix κ → Ω} {e : Fin (D + 1) → Ix κ} (hfr : IsProjFrame x e) :
    IsGoodProj (coordIdeal ℤ x) (gbPsi e) := by
  intro z hz
  rw [gbPsi_segre]
  rw [gb_mcPts_eq] at hz
  obtain ⟨k, hk⟩ := exists_proj_ne_zero hfr hz
  intro h0
  exact hk (congrFun h0 k)
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry

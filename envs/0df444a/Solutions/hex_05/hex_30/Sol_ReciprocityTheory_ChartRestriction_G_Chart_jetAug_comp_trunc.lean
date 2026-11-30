-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Chart.jetAug_comp_trunc
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T09:17:19.304627+00:00
-- url     : https://prove2.me/submissions/09d9d53a-eecf-464e-89aa-4415818f0a06

import Definitions.hex_31.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_SpanXLeKerAevalZero
import Definitions.hex_7d.hex_96.Def_Lemmata_FirstBlockLemmaK_Imports
import Definitions.hex_12.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_AlgChart
import Theorems.hex_7e.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetAug_zR
import Theorems.hex_7e.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jet_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
variable {R : Type} [CommRing R]
namespace ReciprocityTheory.ChartRestriction.G.Chart
theorem _root_.solution (n m : ℕ) : (jetAug R (Fin n) m).comp (jetTruncR R (Fin n) m) = jetAug R (Fin n) (m + 1) :=
  jet_ext fun j => by rw [AlgHom.comp_apply, jetAug_zR]; exact jetAug_zR (R := R) m j
end ReciprocityTheory.ChartRestriction.G.Chart

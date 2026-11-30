-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.cJd_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:24:03.552471+00:00
-- url     : https://prove2.me/submissions/b526a853-392e-4c78-822c-8dd58510b807

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
import Theorems.hex_d5.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_cJd_eq
import Theorems.hex_26.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_cLclm_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
theorem _root_.solution (x₁ β : Fin (2 * r + k + 1) → ℂ) : Formalism.REAL.SmoothOnG ε (cJd x₁ β) := by
  intro g₀ _
  refine ⟨Set.univ, cLclm ε x₁ β, isOpen_univ, trivial, (cLclm ε x₁ β).contDiff.contDiffOn, ?_⟩
  intro g _ hg
  rw [cLclm_apply]
  exact cJd_eq x₁ β hg
end ReciprocityTheory.ChartRestriction.DS.Lap.TDAux

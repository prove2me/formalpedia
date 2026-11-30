-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fdeg.fdegH_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:05:20.464978+00:00
-- url     : https://prove2.me/submissions/82d84b67-95bf-4a43-8afe-967081039542

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_99.hex_2b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntegralNormSqCoef
import Theorems.hex_83.hex_6b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Fdeg_integral_normSq_coef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fdeg
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fdeg
theorem _root_.solution : FdegHEqStatement := by
  intro k r H _ _ σ w d μG hw hF
  unfold Formalism.MainNotions.S.fdegH
  rw [integral_normSq_coef k r H σ w d μG hw hF, hw]
  have hd : d ≠ 0 := ne_of_gt hF.1
  field_simp
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fdeg

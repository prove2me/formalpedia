-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity.cont_gp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:30:18.703636+00:00
-- url     : https://prove2.me/submissions/7e306738-5d4a-4bd4-8707-ecdfaaeff520

import Mathlib
import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Definitions.hex_57.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntSOfSIntFin
import Definitions.hex_91.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_InHolds
import Definitions.hex_b2.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_JSIntFin
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_93.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_ContinuousSecondMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {μW μN : Measure (Mt k r)}
theorem solution (P x : Mat k r) :
    Continuous (fun p : Mt k r × Mt k r => P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Matrix.of; first | fun_prop | continuity | measurability | simp_all | aesop)

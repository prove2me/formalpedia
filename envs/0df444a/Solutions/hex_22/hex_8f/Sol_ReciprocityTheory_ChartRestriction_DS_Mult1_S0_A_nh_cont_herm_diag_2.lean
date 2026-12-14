-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.nh_cont_herm_diag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:46:24.116073+00:00
-- url     : https://prove2.me/submissions/d1f4de96-f06d-4525-9692-de859fbf6de1

import Mathlib
import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_aa.hex_50.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_E0EqSingleNhFst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable (k r' : ℕ)
theorem solution {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    Continuous (fun v : Fin m → ℂ => herm H v v) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all

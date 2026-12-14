-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.ns_meas_G
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:46:52.059481+00:00
-- url     : https://prove2.me/submissions/85aefe4f-7ea6-406a-b6d0-963b8faad563

import Mathlib
import Definitions.hex_aa.hex_50.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_E0EqSingleNhFst
import Definitions.hex_75.hex_95.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_NHeisInt
import Definitions.hex_51.hex_5d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_NIntStep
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
theorem solution (k r' : ℕ) (d : ℝ) :
    Measurable (fun x : HPar k r' => ENNReal.ofReal ((1 + ∑ i, Complex.normSq (x.1 i) + x.2 ^ 2) ^ (-(d / 2)))) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all

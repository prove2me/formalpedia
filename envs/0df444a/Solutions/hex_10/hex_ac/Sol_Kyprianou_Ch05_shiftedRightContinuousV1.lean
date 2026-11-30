-- Prove2me | solution 1 for Kyprianou.Ch05.shiftedRightContinuousV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:43:59.255302+00:00
-- url     : https://prove2.me/submissions/c8ff342d-d232-4671-9aae-c36d921c588a

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Subtracting the stopped value from the path shifted by a finite nonnegative time preserves right continuity. -/
theorem solution
    (f : NNReal → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (r : NNReal) :
    ∀ u, ContinuousWithinAt (fun v => f (r+v)-f r) (Ici u) u := by
  intro u
  have ha : ContinuousWithinAt (fun v : NNReal => r+v) (Ici u) u :=
    (continuous_const.add continuous_id).continuousAt.continuousWithinAt
  have hm : MapsTo (fun v : NNReal => r+v) (Ici u) (Ici (r+u)) :=
    fun v hv => by
      change r+u ≤ r+v
      gcongr
      exact hv
  exact ((hrc (r+u)).comp ha hm).sub continuousWithinAt_const

-- Prove2me | solution 2 for PI.QnHermHaar.mem_testSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:19.596146+00:00
-- url     : https://prove2.me/submissions/50673f08-35ff-47c0-a555-3b43efa04ce6

import Definitions.hex_4e.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_Development
import Definitions.hex_ec.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_RepOnAlgebraMap
import Definitions.hex_79.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_SmoothLevZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff
noncomputable section
open PI PI.QnHermHaar
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Gen
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {i : Fin (r + 1)}
theorem solution {f : Mx k r → ℂ} : f ∈ testSub k r i ↔ TestF k r i f := by 
  exact Iff.rfl

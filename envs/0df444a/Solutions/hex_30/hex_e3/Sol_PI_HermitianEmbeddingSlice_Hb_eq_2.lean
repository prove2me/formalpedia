-- Prove2me | solution 2 for PI.HermitianEmbeddingSlice.Hb_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:30:02.913297+00:00
-- url     : https://prove2.me/submissions/b1bace46-4618-45d9-a5d7-0b4831b84caf

import Definitions.hex_3a.hex_1b.Def_Formalism_PeriodIntegrals_BordSlice
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_b3.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BoundarySlices_WbPartBvecEI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.HermitianEmbeddingSlice
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.GBasic
variable {k r : ℕ}
theorem solution : Hb k = diagonal (dd k) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

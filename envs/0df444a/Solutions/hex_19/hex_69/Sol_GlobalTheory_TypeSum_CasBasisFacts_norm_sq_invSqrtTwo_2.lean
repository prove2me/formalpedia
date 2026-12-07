-- Prove2me | solution 2 for GlobalTheory.TypeSum.CasBasisFacts.norm_sq_invSqrtTwo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:38:10.393246+00:00
-- url     : https://prove2.me/submissions/87a1baaa-fcdc-4294-8955-bb521d0bf679

import Mathlib
import Definitions.hex_2d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InvSqrtTwo
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IndefiniteUnitaryLieOrthonormalBasesProps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasisFacts
variable {n : ℕ}
theorem solution : ‖invSqrtTwo‖ ^ 2 = 1 / 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

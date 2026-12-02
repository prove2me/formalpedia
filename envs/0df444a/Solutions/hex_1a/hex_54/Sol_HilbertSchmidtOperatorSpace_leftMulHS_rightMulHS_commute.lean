-- Prove2me | solution 1 for HilbertSchmidtOperatorSpace.leftMulHS_rightMulHS_commute
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:51:22.711761+00:00
-- url     : https://prove2.me/submissions/af0059e2-a3e9-45cc-8ba6-d82c8146723a

import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_93.hex_53.Def_Quantum_TraceInequality_HilbertSchmidtOperatorSpace

set_option autoImplicit true
open HilbertSchmidtOperatorSpace
open LownerHeinzTheorem
universe u
noncomputable section
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [FiniteDimensional ℂ ℋ]
omit [CompleteSpace ℋ]
namespace HilbertSchmidtOperatorSpace
theorem _root_.solution (A B : QuantumState.B ℋ) :
    Commute (leftMulHS A) (rightMulHS B) := by
  ext T
  change ofOp (A * (toOp T * B)) = ofOp ((A * toOp T) * B)
  rw [mul_assoc]
end HilbertSchmidtOperatorSpace

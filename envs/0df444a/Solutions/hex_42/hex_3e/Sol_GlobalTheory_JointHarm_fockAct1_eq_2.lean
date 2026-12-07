-- Prove2me | solution 2 for GlobalTheory.JointHarm.fockAct1_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:34.559835+00:00
-- url     : https://prove2.me/submissions/771b68f1-ce4b-46a9-b972-74c1d1b7fc6a

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}
theorem solution (Z : Mat p q) : fockAct1 p q r s Z = omAct p q r s (kron1 r s Z) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

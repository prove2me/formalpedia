-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.ColumnFamilies.qs_SymMat_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:35.886737+00:00
-- url     : https://prove2.me/submissions/ac01edcf-b12c-4dfa-99ea-19e7b78ec4fb

import Definitions.hex_90.hex_1a.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_BCoreT
import Definitions.hex_b4.hex_cb.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_QsSymDMatEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies
variable {n : ℕ}
theorem solution (n b : ℕ) : SymMat n b = qs_SM (qs_gC n) b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

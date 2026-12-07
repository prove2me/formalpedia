-- Prove2me | solution 2 for GlobalTheory.CharPair.Down.detR_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:44:23.919078+00:00
-- url     : https://prove2.me/submissions/1aba570d-8359-4f3e-9acd-16f0ecc0cb62

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_be.hex_97.Def_ReciprocityTheory_SemistableReduction_AlgebraicIndependentOfDerivations
import Definitions.hex_ce.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionLowerLeftCommutesEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
noncomputable section
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.Down
variable {P Q R : ℕ}
theorem solution (h : P ≤ R) : detR P Q R h = (blockR (Q := Q) h).det := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

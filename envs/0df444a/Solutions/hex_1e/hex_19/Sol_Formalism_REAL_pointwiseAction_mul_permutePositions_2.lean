-- Prove2me | solution 2 for Formalism.REAL.pointwiseAction_mul_permutePositions
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:20:07.477913+00:00
-- url     : https://prove2.me/submissions/bdde080b-d64c-474a-be53-c24a1c2b5343

import Definitions.hex_39.hex_20.Def_Formalism_RealPlaceAnalysis_StatementU
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open Finset
noncomputable section
open Formalism Formalism.REAL
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n j : ℕ}
theorem solution (E : Fin n → Fin n → Module.End ℂ V) (σ : Equiv.Perm (Fin j)) (c d : Fin n) :
    ptE E c d * permArr V n σ = permArr V n σ * ptE E c d := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

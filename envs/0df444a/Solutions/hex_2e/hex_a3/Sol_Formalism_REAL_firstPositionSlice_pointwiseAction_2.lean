-- Prove2me | solution 2 for Formalism.REAL.firstPositionSlice_pointwiseAction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:21:55.798145+00:00
-- url     : https://prove2.me/submissions/7f88acd2-26c8-44f2-8c3f-c12a0ddd2988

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
theorem solution (E : Fin n → Fin n → Module.End ℂ V) (α' : Fin j → Fin n × Fin n) (c d : Fin n)
    (F : Arr V n (j+1)) : sliceLin V n α' (ptE E c d F) = ptE E c d (sliceLin V n α' F) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

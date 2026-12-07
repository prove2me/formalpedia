-- Prove2me | solution 2 for Formalism.REAL.indexArray_inner
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:55.646648+00:00
-- url     : https://prove2.me/submissions/581d5912-aba5-41f6-8bf6-e94de7ece849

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
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n j : ℕ}
theorem solution (F G : Arr V n j) : ⟪F, G⟫_ℂ = ∑ α, ⟪F α, G α⟫_ℂ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

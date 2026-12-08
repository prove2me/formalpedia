-- Prove2me | solution 3 for Formalism.REAL.firstPositionSlice_pointwiseAction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:52:36.956327+00:00
-- url     : https://prove2.me/submissions/a7f3f748-35f1-4e9c-b717-d4bf6ef8fa0f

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sliceLin; try unfold ptE; first | rfl | omega | ring | norm_num | simp_all | grind)

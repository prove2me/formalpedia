-- Prove2me | solution 2 for GlobalTheory.Eis.Conv.val_cti
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:48.069889+00:00
-- url     : https://prove2.me/submissions/63ebd4c7-2e48-41b9-ae60-b3f2adec7328

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {A : Type} [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  (e : n ⊕ n ≃ ι)
theorem solution (σ : A →+* A) (g : GL n A) : (cti σ g).1 = cT σ g⁻¹.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

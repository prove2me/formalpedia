-- Prove2me | solution 2 for GlobalTheory.Eis.Conv.val_uni
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:16.25248+00:00
-- url     : https://prove2.me/submissions/4f2ca71b-23f5-4fd0-b2e9-57d6f1cc5d8a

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
theorem solution (S : Matrix n n A) : (uni e S).1 = (fromBlocks 1 S 0 1).submatrix e.symm e.symm := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

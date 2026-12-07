-- Prove2me | solution 2 for GlobalTheory.HeckeFamilyMatrices.TrOld.rep_none_11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:07.410116+00:00
-- url     : https://prove2.me/submissions/a19ed562-d8d1-4a4f-9425-2cc3e0cba33c

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_5c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusOldformTraceToGammaZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.TrOld
variable {N l : ℕ} {a b : ℤ} {h : (l : ℤ) * b - N * a = 1}
theorem solution : mat (rep N l a b h none) 1 1 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

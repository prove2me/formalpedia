-- Prove2me | solution 2 for GlobalTheory.KZ.SSPotB_iff_SSPotA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:31:24.383663+00:00
-- url     : https://prove2.me/submissions/ecbd79b7-b3a4-4e83-8334-368aefa9aa77

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix
open GlobalTheory GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
theorem solution {N l w : ℕ} {lam : Letter → ℂ} : SSPotB N l w lam ↔ SSPotA N l w lam := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

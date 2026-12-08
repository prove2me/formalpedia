-- Prove2me | solution 2 for GlobalTheory.KroneckerCongruence.ent_ofSL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:15:01.287821+00:00
-- url     : https://prove2.me/submissions/be49bd22-2f8a-4054-b704-95d2bfb727bc

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KroneckerCongruence
theorem solution (γ : SL(2, ℤ)) (i j : Fin 2) : ent (ofSL γ) i j = ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℚ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

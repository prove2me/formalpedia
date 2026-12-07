-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.BZPsiPG.QLevi.two_false_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:21:43.394063+00:00
-- url     : https://prove2.me/submissions/4a9a22ab-5cc6-4cc0-947e-47c0f92eb914

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_b0.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviBlockMemParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.QLevi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (i t : ℕ) (a : Fin i) :
    two (stdSum (rfl : i + t = i + t)) ⟨false, a⟩ = Fin.castAdd t a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.wirtWord_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:23:24.331985+00:00
-- url     : https://prove2.me/submissions/cd59d3a6-bd8f-4f9b-a498-34183e3806cd

import Mathlib
import Definitions.hex_0e.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OmegaFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Complex
open scoped nonZeroDivisors ContDiff
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization
variable (F : Type) [Field F] [NumberField F]
variable {F}
theorem solution {Φ : Type} [Fintype Φ] (w : Φ × Bool) (ws : List (Φ × Bool)) (g : (Φ → ℂ) → ℂ) :
    wirtWord (w :: ws) g = wirt w.1 w.2 (wirtWord ws g) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 1 for GlobalTheory.UnitaryTrick.lastIx_pos
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:42:56.392044+00:00
-- url     : https://prove2.me/submissions/51fc41f2-f936-43f3-b1da-780db126333b

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
open GlobalTheory GlobalTheory.UnitaryTrick
variable {R S : ℕ}
theorem solution (a : Ix R S) : a = lastIx a ∨ posC a (lastIx a) := by
  rcases a with i | i <;> simp only [lastIx, posC, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, Fin.lt_def] <;>
    have := i.2 <;> omega

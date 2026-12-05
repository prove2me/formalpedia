-- Prove2me | solution 1 for GlobalTheory.UnitaryTrick.lastIx_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:59:52.960083+00:00
-- url     : https://prove2.me/submissions/d82ba841-4aa1-4133-9687-a2df5665a695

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
theorem solution {a b : Ix R S} (h : sameBlock a b) : lastIx a = lastIx b := by
  cases a <;> cases b <;> simp_all [sameBlock, lastIx]

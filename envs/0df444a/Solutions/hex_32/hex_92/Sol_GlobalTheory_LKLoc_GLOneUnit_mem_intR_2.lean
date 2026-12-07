-- Prove2me | solution 2 for GlobalTheory.LKLoc.GLOneUnit.mem_intR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:27.851092+00:00
-- url     : https://prove2.me/submissions/abcb46a7-36b2-42e2-808d-e5230c76b286

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
import Definitions.hex_a4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NvEqOneOfIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
noncomputable section
open GlobalTheory GlobalTheory.LKLoc GlobalTheory.LKLoc.GLOneUnit
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ)
theorem solution {x : Kn p K r} : x ∈ intR p K r ↔ ‖(x : PadicAlgCl p)‖ ≤ 1 := by 
  exact Iff.rfl

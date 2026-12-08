-- Prove2me | solution 3 for GlobalTheory.LKLoc.mem_intR_iff_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:56:16.297478+00:00
-- url     : https://prove2.me/submissions/8e4143fc-fc61-4aa4-958b-acf1c46b20af

import Mathlib
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_f0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIffIntegralEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
open GlobalTheory GlobalTheory.LKLoc
theorem solution (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ)
    (x : Kn p K r) : x ∈ intR p K r ↔ ‖x‖ ≤ 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold intR; first | rfl | simp_all | ring | omega | grind | aesop)

-- Prove2me | solution 1 for OpenQuantumProblem35.constantConfig_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T23:06:24.835316+00:00
-- url     : https://prove2.me/submissions/2e67b52f-432b-4ad1-a3dc-f1feabdddcc7

module
public import Mathlib
public import Definitions.hex_86.hex_2a.Def_AME125_Defs
public import Theorems.hex_85.hex_49.Thm_OpenQuantumProblem35_mkStateVector_apply
public import Theorems.hex_f9.hex_12.Thm_OpenQuantumProblem35_permuteState_apply
public import Theorems.hex_c7.hex_59.Thm_OpenQuantumProblem35_combineFirst_leftIndex
public import Theorems.hex_0f.hex_01.Thm_OpenQuantumProblem35_combineFirst_rightIndex
public import Theorems.hex_c1.hex_b1.Thm_OpenQuantumProblem35_card_config
public import Theorems.hex_65.hex_8d.Thm_OpenQuantumProblem35_diagonalState_apply
attribute [local simp] OpenQuantumProblem35.mkStateVector_apply
attribute [local simp] OpenQuantumProblem35.permuteState_apply
attribute [local simp] OpenQuantumProblem35.combineFirst_leftIndex
attribute [local simp] OpenQuantumProblem35.combineFirst_rightIndex
attribute [local simp] OpenQuantumProblem35.card_config
attribute [local simp] OpenQuantumProblem35.diagonalState_apply

set_option autoImplicit false
@[expose] public section
public section
open scoped BigOperators
open OpenQuantumProblem35
namespace OpenQuantumProblem35
theorem _root_.solution {n d : ℕ} (hn : 1 ≤ n) :
    Function.Injective (@constantConfig n d) := by
  let i0 : Fin n := ⟨0, Nat.succ_le_iff.mp hn⟩
  intro a b h
  have h0 := congrArg (fun f => f i0) h
  simpa [constantConfig] using h0
end OpenQuantumProblem35

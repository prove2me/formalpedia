-- Prove2me | solution 1 for LLexpr.NormalForm.eval_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T10:16:52.79283+00:00
-- url     : https://prove2.me/submissions/2453fe5d-92fb-406a-bc85-e152c9d770a2

module
public import Definitions.hex_c3.hex_ac.Def_LeanPool_OrderClosures_BanLat_Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Definitions.hex_8e.hex_1e.Def_LeanPool_OrderClosures_BanLat_LLexpr
public import Theorems.hex_37.hex_d7.Thm_LLexpr_eval_zero
public import Theorems.hex_91.hex_66.Thm_LLexpr_eval_var
public import Theorems.hex_79.hex_13.Thm_LLexpr_eval_add
public import Theorems.hex_64.hex_40.Thm_LLexpr_eval_smul
public import Theorems.hex_55.hex_07.Thm_LLexpr_eval_sup
public import Theorems.hex_92.hex_3d.Thm_LLexpr_eval_inf
public import Theorems.hex_fa.hex_7c.Thm_LLexpr_eval_reindexExpr
public import Theorems.hex_c3.hex_17.Thm_LLexpr_SupLinearCombination_eval_singleton
public import Theorems.hex_cd.hex_ec.Thm_LLexpr_SupLinearCombination_eval_add
public import Theorems.hex_fe.hex_3d.Thm_LLexpr_SupLinearCombination_eval_sup
public import Theorems.hex_e5.hex_16.Thm_LLexpr_SupLinearCombination_eval_smul
attribute [local simp] LLexpr.eval_zero
attribute [local simp] LLexpr.eval_var
attribute [local simp] LLexpr.eval_add
attribute [local simp] LLexpr.eval_smul
attribute [local simp] LLexpr.eval_sup
attribute [local simp] LLexpr.eval_inf
attribute [local simp] LLexpr.eval_reindexExpr
attribute [local simp] LLexpr.SupLinearCombination.eval_singleton
attribute [local simp] LLexpr.SupLinearCombination.eval_add
attribute [local simp] LLexpr.SupLinearCombination.eval_sup
attribute [local simp] LLexpr.SupLinearCombination.eval_smul
section
@[expose] public section
namespace LLexpr
open scoped BigOperators
variable {n : ℕ}
section Evaluation
variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [VectorLattice X]
end Evaluation
section Combinations
variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [VectorLattice X]
end Combinations
namespace SupLinearCombination
@[simp] private theorem linearCombination_zero_coeff {X : Type*} [AddCommGroup X]
    [Module ℝ X] (x : Fin n → X) :
    Fintype.linearCombination ℝ x (fun _ : Fin n => 0) = 0 := by
  change Fintype.linearCombination ℝ x (0 : Fin n → ℝ) = 0
  exact map_zero (Fintype.linearCombination ℝ x)
end SupLinearCombination
namespace NormalForm
end NormalForm
end LLexpr
end
end

set_option autoImplicit true
@[expose] public section
public section
open LLexpr
open scoped BigOperators
variable {n : ℕ}
open LLexpr.NormalForm
namespace LLexpr.NormalForm
theorem _root_.solution {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [VectorLattice X] (x : Fin n → X) :
    (zero : NormalForm n).eval x = 0 := by
  simp [eval, zero]
end LLexpr.NormalForm

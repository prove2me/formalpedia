-- Prove2me | solution 1 for Erdos274.ExpWeight.tsum_pi_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:42.260996+00:00
-- url     : https://prove2.me/submissions/2444c4e1-1793-4cc8-9191-944ba603b392

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
attribute [local simp] Erdos274.ExpWeight.W_empty

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExpWeight
open scoped ENNReal
open Set
variable {ι : Type*} [Fintype ι]
variable {r : ι → ℝ≥0∞}
namespace Erdos274.ExpWeight
theorem _root_.solution : ∀ (n : ℕ) (f : Fin n → ℕ → ℝ≥0∞),
    ∑' z : Fin n → ℕ, ∏ i, f i (z i) = ∏ i, ∑' m, f i m
  | 0, f => by
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℕ) fun b hb ↦ (hb (Subsingleton.elim _ _)).elim]
    simp
  | n + 1, f => by
    rw [← (Fin.consEquiv fun _ ↦ ℕ).tsum_eq (fun z ↦ ∏ i, f i (z i)), ENNReal.tsum_prod']
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, solution n (fun i ↦ f i.succ)]
end Erdos274.ExpWeight

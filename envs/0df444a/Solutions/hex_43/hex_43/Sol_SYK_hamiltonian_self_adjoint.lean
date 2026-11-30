-- Prove2me | solution 1 for SYK.hamiltonian_self_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:00:11.608037+00:00
-- url     : https://prove2.me/submissions/1de483c1-128f-4e5f-ae42-0549ce79df00

module
public import Definitions.hex_d7.hex_52.Def_SYK_Model_Definitions
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Theorems.hex_20.hex_cf.Thm_SYK_MajoranaSystem_interactionOperator_star
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
attribute [local simp] SYK.length_orderedIndices



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexConjugate
open SYK
namespace SYK
theorem _root_.solution
    {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (P : Params) (M : MajoranaSystem P.N A)
    (J : InteractionIndex P.N P.q → ℝ) :
    star (hamiltonian P M J) = hamiltonian P M J := by
  classical
  rw [hamiltonian, star_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [star_smul, M.interactionOperator_star P.q_even]
  simp
end SYK

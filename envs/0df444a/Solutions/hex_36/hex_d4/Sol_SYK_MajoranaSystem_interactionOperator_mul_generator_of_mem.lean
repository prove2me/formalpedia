-- Prove2me | solution 1 for SYK.MajoranaSystem.interactionOperator_mul_generator_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:00:11.10004+00:00
-- url     : https://prove2.me/submissions/d7b9c0c9-0eb2-419e-8217-e63023701c6c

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
public import Theorems.hex_4d.hex_6f.Thm_SYK_MajoranaSystem_psiProduct_mul_generator_of_mem
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
attribute [local simp] SYK.length_orderedIndices



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexConjugate
open SYK
open SYK.MajoranaSystem
variable {N q : ℕ} {A : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
namespace SYK.MajoranaSystem
theorem _root_.solution
    (hq : Even q) (s : InteractionIndex N q) (i : Fin N) (hi : i ∈ s.1) :
    M.interactionOperator s * M.ψ i = -(M.ψ i * M.interactionOperator s) := by
  have hqpos : 0 < q := by
    have := Finset.card_pos.mpr ⟨i, hi⟩
    simpa [s.2] using this
  have hodd : Odd (q - 1) := by
    obtain ⟨m, hm⟩ := hq
    exact ⟨m - 1, by omega⟩
  rw [interactionOperator, Algebra.smul_mul_assoc, M.psiProduct_mul_generator_of_mem s i hi,
    hodd.neg_one_pow, neg_one_smul, smul_neg, Algebra.mul_smul_comm]
end SYK.MajoranaSystem

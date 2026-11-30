-- Prove2me | solution 1 for SYK.MajoranaSystem.exists_gauge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:01:28.206357+00:00
-- url     : https://prove2.me/submissions/27d0d18b-c68e-461a-bcca-4c5bd4facca1

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Theorems.hex_ac.hex_80.Thm_SYK_MajoranaSystem_listProduct_mul_generator
public import Theorems.hex_c7.hex_32.Thm_SYK_MajoranaSystem_majorana_sq
public import Theorems.hex_4d.hex_6f.Thm_SYK_MajoranaSystem_psiProduct_mul_generator_of_mem
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero


section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
namespace SYK
namespace MajoranaSystem
variable {N : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
private theorem listProduct_mul_reverse (l : List (Fin N)) :
    (l.map M.ψ).prod * (l.reverse.map M.ψ).prod = 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
      List.prod_append, List.map_nil, List.prod_nil, mul_one]
    rw [mul_assoc, ← mul_assoc (l.map M.ψ).prod, ih, one_mul, M.majorana_sq]
private theorem reflection_mul_inv (x : Fin N) : M.reflection x * M.reflectionInv x = 1 :=
  M.listProduct_mul_reverse _
private theorem reflectionInv_mul (x : Fin N) : M.reflectionInv x * M.reflection x = 1 := by
  have := M.listProduct_mul_reverse (orderedIndices (complementIndex x)).reverse
  rw [List.reverse_reverse] at this
  exact this
private theorem reflection_mul_generator (hN : Even N) (x j : Fin N) :
    M.reflection x * M.ψ j =
      (if j = x then (-1 : ℂ) else 1) • (M.ψ j * M.reflection x) := by
  by_cases hjx : j = x
  · subst hjx
    have hnot : j ∉ orderedIndices (complementIndex j) := by
      simp [orderedIndices, complementIndex]
    have h := M.listProduct_mul_generator j (orderedIndices (complementIndex j)) hnot
    rw [length_orderedIndices] at h
    have hodd : Odd (N - 1) := by
      have := j.pos
      obtain ⟨m, hm⟩ := hN
      exact ⟨m - 1, by omega⟩
    rw [hodd.neg_one_pow] at h
    simpa [reflection, psiProduct] using h
  · have hmem : j ∈ (complementIndex x).1 := by simp [complementIndex, hjx]
    have h := M.psiProduct_mul_generator_of_mem (complementIndex x) j hmem
    have hev : Even (N - 1 - 1) := by
      obtain ⟨m, hm⟩ := hN
      exact ⟨m - 1, by omega⟩
    rw [hev.neg_one_pow] at h
    simpa [reflection, hjx] using h
end MajoranaSystem
end SYK
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK
open SYK.MajoranaSystem
variable {N : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
namespace SYK.MajoranaSystem
theorem _root_.solution (hN : Even N) (S : Finset (Fin N)) :
    ∃ U V : A, U * V = 1 ∧ V * U = 1 ∧
      ∀ j, U * M.ψ j = (if j ∈ S then (-1 : ℂ) else 1) • (M.ψ j * U) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 1, by simp, by simp, fun j => by simp⟩
  | @insert x S hx ih =>
    obtain ⟨U, V, hUV, hVU, hU⟩ := ih
    refine ⟨M.reflection x * U, V * M.reflectionInv x, ?_, ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc U, hUV, one_mul, M.reflection_mul_inv]
    · rw [mul_assoc, ← mul_assoc (M.reflectionInv x), M.reflectionInv_mul, one_mul, hVU]
    · intro j
      rw [mul_assoc, hU j, Algebra.mul_smul_comm, ← mul_assoc, M.reflection_mul_generator hN,
        Algebra.smul_mul_assoc, smul_smul, mul_assoc]
      congr 1
      by_cases hj : j = x
      · subst hj; simp [hx]
      · simp [hj]
end SYK.MajoranaSystem

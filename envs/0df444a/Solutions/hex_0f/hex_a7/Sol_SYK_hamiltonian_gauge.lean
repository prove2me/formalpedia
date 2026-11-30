-- Prove2me | solution 1 for SYK.hamiltonian_gauge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:03:23.793726+00:00
-- url     : https://prove2.me/submissions/4c9ed82d-fbfe-4e26-916d-fa4841bfc264

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Theorems.hex_03.hex_a7.Thm_SYK_MajoranaSystem_exists_gauge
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
private theorem mul_listProduct {U : A} {ε : Fin N → ℂ}
    (h : ∀ j, U * M.ψ j = ε j • (M.ψ j * U)) (l : List (Fin N)) :
    U * (l.map M.ψ).prod = (l.map ε).prod • ((l.map M.ψ).prod * U) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, h i, Algebra.smul_mul_assoc, mul_assoc, ih, Algebra.mul_smul_comm,
      smul_smul, mul_assoc]
private theorem mul_interactionOperator {q : ℕ} {U : A} {ε : Fin N → ℂ}
    (h : ∀ j, U * M.ψ j = ε j • (M.ψ j * U)) (s : InteractionIndex N q) :
    U * M.interactionOperator s = (∏ j ∈ s.1, ε j) • (M.interactionOperator s * U) := by
  have hl := M.mul_listProduct h (orderedIndices s)
  have hprod : ((orderedIndices s).map ε).prod = ∏ j ∈ s.1, ε j := by
    rw [← List.prod_toFinset _ (by simp [orderedIndices])]
    simp [orderedIndices]
  rw [hprod] at hl
  change U * M.psiProduct s = _ • (M.psiProduct s * U) at hl
  rw [interactionOperator, Algebra.mul_smul_comm, hl, Algebra.smul_mul_assoc, smul_comm]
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
namespace SYK
theorem _root_.solution {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (P : Params) (hN : Even P.N) (M : MajoranaSystem P.N A) (J : InteractionIndex P.N P.q → ℝ)
    (s : Fin P.N → ℝ) (hs : ∀ x, s x = 1 ∨ s x = -1) :
    ∃ U V : A, U * V = 1 ∧ V * U = 1 ∧
      hamiltonian P M (fun I => signCharacter s I * J I) = U * hamiltonian P M J * V := by
  classical
  obtain ⟨U, V, hUV, hVU, hU⟩ := M.exists_gauge hN (Finset.univ.filter fun x => s x = -1)
  have hε : ∀ j, (if j ∈ Finset.univ.filter (fun x => s x = -1) then (-1 : ℂ) else 1) =
      ((s j : ℝ) : ℂ) := by
    intro j
    rcases hs j with h | h <;> norm_num [h]
  simp only [hε] at hU
  refine ⟨U, V, hUV, hVU, ?_⟩
  have key : U * hamiltonian P M J =
      hamiltonian P M (fun I => signCharacter s I * J I) * U := by
    rw [hamiltonian, hamiltonian, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Algebra.mul_smul_comm, M.mul_interactionOperator hU, smul_smul,
      Algebra.smul_mul_assoc]
    congr 1
    simp [signCharacter, mul_comm]
  rw [key, mul_assoc, hUV, mul_one]
end SYK

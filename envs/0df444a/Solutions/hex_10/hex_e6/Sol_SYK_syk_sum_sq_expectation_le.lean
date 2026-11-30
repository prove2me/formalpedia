-- Prove2me | solution 1 for SYK.syk_sum_sq_expectation_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:08:25.070523+00:00
-- url     : https://prove2.me/submissions/421130da-3760-4a20-a03c-807eafec7111

module
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_ca.hex_bc.Def_SYK_SuperConcentration_DensityMatrix
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_d5.hex_5d.Def_SYK_SuperConcentration_MajoranaBound
public import Theorems.hex_d1.hex_04.Thm_SYK_MajoranaSystem_anticommute
public import Theorems.hex_79.hex_92.Thm_SYK_MajoranaSystem_interactionOperator_sq
public import Theorems.hex_20.hex_cf.Thm_SYK_MajoranaSystem_interactionOperator_star
public import Theorems.hex_b3.hex_f8.Thm_SYK_MajoranaSystem_listProduct_eq_sign_smul_of_perm
public import Theorems.hex_ac.hex_80.Thm_SYK_MajoranaSystem_listProduct_mul_generator
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_42.hex_bb.Thm_SYK_sum_sq_expectation_le_one
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero


section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped Matrix.Norms.Operator
namespace SYK
section FixedCore
variable {N q : ℕ}
namespace MajoranaSystem
variable {A : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
private theorem psiProduct_extend_eq_smul
    (hq : 0 < q) (C : InteractionIndex N (q - 1)) (j : Outside C) :
    ∃ c : ℂ, M.psiProduct (extendInteraction hq C j) =
      c • (M.ψ j.1 * M.psiProduct C) := by
  have hperm : List.Perm
      (orderedIndices (extendInteraction hq C j))
      (j.1 :: orderedIndices C) := by
    apply (List.perm_ext_iff_of_nodup (by simp [orderedIndices])
      (by simp [orderedIndices, j.2])).2
    intro i
    simp [orderedIndices, extendInteraction]
  obtain ⟨c, _hsign, hc⟩ := M.listProduct_eq_sign_smul_of_perm _ _ hperm
  exact ⟨c, by simpa [psiProduct] using hc⟩
private theorem extendInteraction_anticommute
    (hq0 : 0 < q) (hq : Even q)
    (C : InteractionIndex N (q - 1))
    (j k : Outside C) (hjk : j ≠ k) :
    M.interactionOperator (extendInteraction hq0 C j) *
        M.interactionOperator (extendInteraction hq0 C k) =
      -(M.interactionOperator (extendInteraction hq0 C k) *
        M.interactionOperator (extendInteraction hq0 C j)) := by
  rcases M.psiProduct_extend_eq_smul hq0 C j with ⟨cⱼ, hcⱼ⟩
  rcases M.psiProduct_extend_eq_smul hq0 C k with ⟨cₖ, hcₖ⟩
  let D : A := M.psiProduct C
  have hjmem : j.1 ∉ orderedIndices C := by
    simpa [orderedIndices] using j.2
  have hkmem : k.1 ∉ orderedIndices C := by
    simpa [orderedIndices] using k.2
  have hodd : Odd (q - 1) := by
    rcases hq with ⟨m, rfl⟩
    exact ⟨m - 1, by omega⟩
  have hDⱼ : D * M.ψ j.1 = -(M.ψ j.1 * D) := by
    have h := M.listProduct_mul_generator j.1 (orderedIndices C) hjmem
    rw [length_orderedIndices, hodd.neg_one_pow] at h
    simpa [D, psiProduct] using h
  have hDₖ : D * M.ψ k.1 = -(M.ψ k.1 * D) := by
    have h := M.listProduct_mul_generator k.1 (orderedIndices C) hkmem
    rw [length_orderedIndices, hodd.neg_one_pow] at h
    simpa [D, psiProduct] using h
  have hjk' : j.1 ≠ k.1 := by
    intro h
    apply hjk
    exact Subtype.ext h
  have hψ : M.ψ j.1 * M.ψ k.1 = -(M.ψ k.1 * M.ψ j.1) :=
    M.anticommute hjk'
  have hbase :
      (M.ψ j.1 * D) * (M.ψ k.1 * D) =
        -((M.ψ k.1 * D) * (M.ψ j.1 * D)) := by
    calc
      (M.ψ j.1 * D) * (M.ψ k.1 * D) =
          M.ψ j.1 * (D * M.ψ k.1) * D := by simp only [mul_assoc]
      _ = M.ψ j.1 * (-(M.ψ k.1 * D)) * D := by rw [hDₖ]
      _ = -((M.ψ j.1 * M.ψ k.1) * (D * D)) := by noncomm_ring
      _ = (M.ψ k.1 * M.ψ j.1) * (D * D) := by rw [hψ]; simp
      _ = -(M.ψ k.1 * (D * M.ψ j.1) * D) := by rw [hDⱼ]; noncomm_ring
      _ = -((M.ψ k.1 * D) * (M.ψ j.1 * D)) := by simp only [mul_assoc]
  rw [interactionOperator, interactionOperator, hcⱼ, hcₖ,
    smul_smul, smul_smul, smul_mul_smul_comm, smul_mul_smul_comm, hbase]
  simp [D, mul_comm]
end MajoranaSystem
private theorem sum_over_extensions (hq : 0 < q)
    (f : InteractionIndex N q → ℝ) :
    ∑ C : InteractionIndex N (q - 1),
      ∑ j : Outside C, f (extendInteraction hq C j) =
    (q : ℝ) * ∑ I : InteractionIndex N q, f I := by
  calc
    ∑ C : InteractionIndex N (q - 1),
        ∑ j : Outside C, f (extendInteraction hq C j) =
      ∑ p : Σ C : InteractionIndex N (q - 1), Outside C,
        f (extendInteraction hq p.1 p.2) := by
          exact (Fintype.sum_sigma'
            (fun C j ↦ f (extendInteraction hq C j))).symm
    _ = ∑ p : Σ I : InteractionIndex N q, ChosenPoint I, f p.1 := by
      exact Fintype.sum_equiv (extensionEquiv hq) _ _ (fun _ ↦ rfl)
    _ = ∑ I : InteractionIndex N q, ∑ _j : ChosenPoint I, f I := by
      exact Fintype.sum_sigma' (fun I (_j : ChosenPoint I) ↦ f I)
    _ = (q : ℝ) * ∑ I : InteractionIndex N q, f I := by
      simp [show ∀ I : InteractionIndex N q,
        I.1.card = q from fun I ↦ I.2, Finset.mul_sum]
end FixedCore
section ExactSYKBound
variable {N q : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
end ExactSYKBound
end SYK
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped Matrix.Norms.Operator
open SYK
variable {N q : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
namespace SYK
theorem _root_.solution
    (hq0 : 0 < q) (hq : Even q)
    (M : MajoranaSystem N (Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : IsDensityMatrix ρ) :
    ∑ I : InteractionIndex N q,
        ‖expectation ρ (M.interactionOperator I)‖ ^ 2 ≤
      (Nat.choose N (q - 1) : ℝ) / q := by
  let f : InteractionIndex N q → ℝ := fun I ↦
    ‖expectation ρ (M.interactionOperator I)‖ ^ 2
  have hcore (C : InteractionIndex N (q - 1)) :
      ∑ j : Outside C, f (extendInteraction hq0 C j) ≤ 1 := by
    simpa [f] using
      (sum_sq_expectation_le_one ρ
        (fun j : Outside C ↦ M.interactionOperator
          (extendInteraction hq0 C j)) hρ
        (fun j ↦ M.interactionOperator_star hq _)
        (fun j ↦ M.interactionOperator_sq hq _)
        (fun j k hjk ↦
          M.extendInteraction_anticommute hq0 hq C j k hjk))
  have hsum :
      ∑ C : InteractionIndex N (q - 1),
          ∑ j : Outside C, f (extendInteraction hq0 C j) ≤
        Nat.choose N (q - 1) := by
    calc
      ∑ C : InteractionIndex N (q - 1),
          ∑ j : Outside C, f (extendInteraction hq0 C j) ≤
          ∑ _C : InteractionIndex N (q - 1), (1 : ℝ) :=
        Finset.sum_le_sum fun C _ ↦ hcore C
      _ = Nat.choose N (q - 1) := by
        simp [Fintype.card_finset_len]
  rw [sum_over_extensions hq0] at hsum
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  dsimp [f] at hsum ⊢
  apply (le_div_iff₀ hqR).2
  simpa [mul_comm] using hsum
end SYK

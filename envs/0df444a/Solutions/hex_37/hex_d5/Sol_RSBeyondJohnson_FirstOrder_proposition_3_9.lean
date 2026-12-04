-- Prove2me | solution 1 for RSBeyondJohnson.FirstOrder.proposition_3_9
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:13:34.803898+00:00
-- url     : https://prove2.me/submissions/e50dceae-d276-4677-8ef7-1247312a4061

import Definitions.hex_c0.hex_b0.Def_RSBeyondJohnson_FirstOrder_Interpolation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.Roots

open Polynomial RSBeyondJohnson.FirstOrder
open RSListDecodingCapacity.AllRates (agreement hasseJetEval)

theorem solution {F : Type*} [Field F] {n : ℕ} (α y : Fin n → F)
    (hα : Function.Injective α) (d m D A : ℕ) (hm : 1 ≤ m) (hA1 : 1 ≤ A) (hAn : A ≤ n)
    (𝒬 : Submodule F (MvPolynomial (Option (Fin (d + 1))) F)) [FiniteDimensional F 𝒬]
    {M : Fin n → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    (Φ : ∀ i, 𝒬 →ₗ[F] M i)
    (hΦ : ∀ (i : Fin n) (Q : 𝒬), Φ i Q = 0 → ∀ P : F[X], P.eval (α i) = y i →
      (X - C (α i)) ^ m ∣ hasseJetEval d (Q : MvPolynomial _ F) P)
    (hspec : ∀ Q ∈ 𝒬, ∀ P : F[X], P.natDegree ≤ D →
      (hasseJetEval d Q P).degree < ((m * A : ℕ) : WithBot ℕ))
    (hdim : ∑ i, Module.finrank F (LinearMap.range (Φ i)) < Module.finrank F 𝒬) :
    ∃ Q ∈ 𝒬, IsExplainer α y (D + 1) A d Q := by
  classical
  let L : 𝒬 →ₗ[F] (∀ i, LinearMap.range (Φ i)) := LinearMap.pi fun i => (Φ i).rangeRestrict
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hz
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hz)
    rw [Module.finrank_pi_fintype] at hle
    exact (not_le_of_gt hdim) hle
  obtain ⟨Q, hQ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hzero : ∀ i, Φ i Q = 0 := by
    intro i
    have eq : L Q = 0 := hQ
    exact congrArg Subtype.val (congrFun eq i)
  refine ⟨Q, Q.property, fun e => hne (Subtype.ext e), ?_⟩
  intro P hdeg hagree
  have hP : P.natDegree ≤ D := by
    by_cases h : P = 0
    · simp [h]
    · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h).mpr hdeg)
  let S := Finset.univ.filter fun i => P.eval (α i) = y i
  have hcard : A ≤ S.card := hagree
  let R := hasseJetEval d (Q : MvPolynomial _ F) P
  have hdiv : (∏ i ∈ S, (X - C (α i)) ^ m) ∣ R := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact (pairwise_coprime_X_sub_C hα hij).pow
    · intro i hi
      exact hΦ i Q (hzero i) P (Finset.mem_filter.mp hi).2
  by_contra hR
  have hle := natDegree_le_of_dvd hdiv hR
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (α i)).pow m)] at hle
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, one_mul, Finset.sum_const,
    smul_eq_mul] at hle
  have hlt : R.natDegree < m * A := (natDegree_lt_iff_degree_lt hR).mpr (hspec Q Q.property P hP)
  exact (not_le_of_gt hlt) ((Nat.mul_le_mul_left m hcard).trans (by simpa [Nat.mul_comm] using hle))

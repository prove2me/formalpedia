-- Prove2me | solution 1 for NullConeAppendixE.finite_closed_contractions
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:28:00.473485+00:00
-- url     : https://prove2.me/submissions/b3c40fdc-5e17-4ece-a1e7-bc470314d439

import Mathlib
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped BigOperators

theorem solution
    {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [DecidableEq ι]
    (e : HilbertBasis ι ℂ H) (C : H →L[ℂ] K) {m K₁ k₂ ρ : ℝ}
    (hm : 0 < m) (hK : 0 < K₁) (hk : 0 < k₂) (hρ : 0 < ρ)
    (contractive : ‖C‖ ≤ 1) (weight_floor : ∀ i, m ≤ ‖C (e i)‖ ^ 2)
    (U V : Finset ι → ℝ) :
    let Z₁ : Finset ι → ℝ := fun P => ∑ i ∈ P, ‖C (e i)‖ ^ 2
    let Z₂ : Finset ι → ℝ := fun P =>
      ∑ i ∈ P, ∑ j ∈ P, ‖inner ℂ (C (e i)) (C (e j))‖ ^ 2
    (∀ P : Finset ι, P.Nonempty →
      Z₁ P ≤ K₁ * U P ∧ k₂ * V P ≤ Z₂ P ∧ ρ * (U P) ^ 2 ≤ V P) →
    ∀ {κ : Type*} (b : HilbertBasis κ ℂ H) (A : H →L[ℂ] H),
      Summable (fun i => ‖inner ℂ (b i) (A (b i))‖) ∧
        (∑' i, ‖inner ℂ (b i) (A (b i))‖) ≤
          (K₁ ^ 2 / (k₂ * ρ * m)) * ‖A‖ := by
  intro Z₁ Z₂ h κ b A
  -- Step A: every finite set of indices has cardinality ≤ N
  have key : ∀ P : Finset ι, (P.card : ℝ) ≤ K₁ ^ 2 / (k₂ * ρ * m) := by
    intro P
    rcases P.eq_empty_or_nonempty with hP | hP
    · subst hP
      rw [Finset.card_empty, Nat.cast_zero]
      positivity
    · obtain ⟨h1, h2, h3⟩ := h P hP
      have h1' : (∑ i ∈ P, ‖C (e i)‖ ^ 2) ≤ K₁ * U P := h1
      have h2' : k₂ * V P ≤ ∑ i ∈ P, ∑ j ∈ P, ‖inner ℂ (C (e i)) (C (e j))‖ ^ 2 := h2
      have hZ : (∑ i ∈ P, ∑ j ∈ P, ‖inner ℂ (C (e i)) (C (e j))‖ ^ 2)
          ≤ ∑ i ∈ P, ‖C (e i)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hb : ∑ j ∈ P, ‖inner ℂ (e j) ((ContinuousLinearMap.adjoint C) (C (e i)))‖ ^ 2
            ≤ ‖(ContinuousLinearMap.adjoint C) (C (e i))‖ ^ 2 :=
          e.orthonormal.sum_inner_products_le ((ContinuousLinearMap.adjoint C) (C (e i)))
        have hDn : ‖ContinuousLinearMap.adjoint C‖ = ‖C‖ :=
          LinearIsometryEquiv.norm_map _ _
        have hadj : ‖(ContinuousLinearMap.adjoint C) (C (e i))‖ ≤ ‖C (e i)‖ := by
          calc ‖(ContinuousLinearMap.adjoint C) (C (e i))‖
              ≤ ‖ContinuousLinearMap.adjoint C‖ * ‖C (e i)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ = ‖C‖ * ‖C (e i)‖ := by rw [hDn]
            _ ≤ 1 * ‖C (e i)‖ := mul_le_mul_of_nonneg_right contractive (norm_nonneg _)
            _ = ‖C (e i)‖ := one_mul _
        calc ∑ j ∈ P, ‖inner ℂ (C (e i)) (C (e j))‖ ^ 2
            = ∑ j ∈ P, ‖inner ℂ (e j) ((ContinuousLinearMap.adjoint C) (C (e i)))‖ ^ 2 := by
              apply Finset.sum_congr rfl
              intro j _
              rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
          _ ≤ ‖(ContinuousLinearMap.adjoint C) (C (e i))‖ ^ 2 := hb
          _ ≤ ‖C (e i)‖ ^ 2 := by
              first
                | gcongr
                | exact pow_le_pow_left₀ (norm_nonneg _) hadj 2
                | nlinarith [hadj, norm_nonneg ((ContinuousLinearMap.adjoint C) (C (e i)))]
      have hmc : m * P.card ≤ ∑ i ∈ P, ‖C (e i)‖ ^ 2 := by
        calc m * (P.card : ℝ) = ∑ i ∈ P, m := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ _ := Finset.sum_le_sum (fun i _ => weight_floor i)
      have hc : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
      have hz1pos : 0 < ∑ i ∈ P, ‖C (e i)‖ ^ 2 := lt_of_lt_of_le (mul_pos hm hc) hmc
      have hu : 0 < U P := by
        by_contra hu
        push_neg at hu
        have := mul_nonpos_of_nonneg_of_nonpos hK.le hu
        linarith
      have h4 : k₂ * ρ * U P * U P ≤ K₁ * U P := by
        have := mul_le_mul_of_nonneg_left h3 hk.le
        nlinarith [this, h2', hZ, h1']
      have hku : k₂ * ρ * U P ≤ K₁ := by
        first
          | exact le_of_mul_le_mul_right h4 hu
          | nlinarith
      rw [le_div_iff₀ (by positivity)]
      have h5 := mul_le_mul_of_nonneg_left (hmc.trans h1') (by positivity : (0:ℝ) ≤ k₂ * ρ)
      have h6 := mul_le_mul_of_nonneg_left hku hK.le
      nlinarith [h5, h6]
  -- Step B: ι is finite
  have hfin : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    haveI := hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (⌈K₁ ^ 2 / (k₂ * ρ * m)⌉₊ + 1)
    have h7 := key s
    rw [hs] at h7
    push_cast at h7
    have h8 := Nat.le_ceil (K₁ ^ 2 / (k₂ * ρ * m))
    linarith
  -- Step C: H finite-dimensional with finrank ≤ N
  haveI : Fintype ι := Fintype.ofFinite ι
  haveI : FiniteDimensional ℂ H := by
    first
      | exact Module.Finite.of_basis e.toOrthonormalBasis.toBasis
      | exact FiniteDimensional.of_fintype_basis e.toOrthonormalBasis.toBasis
  have hrank : (Module.finrank ℂ H : ℝ) ≤ K₁ ^ 2 / (k₂ * ρ * m) := by
    rw [Module.finrank_eq_card_basis e.toOrthonormalBasis.toBasis]
    have := key Finset.univ
    rwa [Finset.card_univ] at this
  -- Step D: bound partial sums over κ
  have hS : ∀ S : Finset κ, ∑ k ∈ S, ‖inner ℂ (b k) (A (b k))‖
      ≤ (K₁ ^ 2 / (k₂ * ρ * m)) * ‖A‖ := by
    intro S
    have hcard : (S.card : ℝ) ≤ K₁ ^ 2 / (k₂ * ρ * m) := by
      have hli : LinearIndependent ℂ (fun k : S => b k) :=
        b.orthonormal.linearIndependent.comp _ Subtype.val_injective
      have h9 := hli.fintype_card_le_finrank
      rw [Fintype.card_coe] at h9
      exact le_trans (by exact_mod_cast h9) hrank
    calc ∑ k ∈ S, ‖inner ℂ (b k) (A (b k))‖ ≤ ∑ k ∈ S, ‖A‖ := by
          apply Finset.sum_le_sum
          intro k _
          calc ‖inner ℂ (b k) (A (b k))‖ ≤ ‖b k‖ * ‖A (b k)‖ := by
                first
                  | exact norm_inner_le_norm _ _
                  | exact norm_inner_le_norm
            _ ≤ ‖b k‖ * (‖A‖ * ‖b k‖) :=
                mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
            _ = ‖A‖ := by rw [b.orthonormal.1 k]; ring
      _ = S.card * ‖A‖ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K₁ ^ 2 / (k₂ * ρ * m)) * ‖A‖ :=
          mul_le_mul_of_nonneg_right hcard (norm_nonneg _)
  -- Step E: conclude
  have hsum : Summable (fun i => ‖inner ℂ (b i) (A (b i))‖) := by
    first
      | exact summable_of_sum_le (fun k => norm_nonneg _) hS
      | exact summable_of_sum_le (by intro k; exact norm_nonneg _) hS
  exact ⟨hsum, le_of_tendsto hsum.hasSum (Filter.Eventually.of_forall hS)⟩

#print axioms solution

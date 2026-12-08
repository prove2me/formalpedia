-- Prove2me | solution 1 for WernerTwoCopy.eq_23
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T10:14:50.698952+00:00
-- url     : https://prove2.me/submissions/236f1d6f-37d2-468f-a6d1-99e9a4a2bd61

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner

open WernerTwoCopy

theorem solution (N : ℕ) (C : Matrix (Fin N) (Fin N) ℂ) :
    ‖C.trace‖ ^ 2 ≤ (C.rank : ℝ) * frobSq C := by
  classical
  set L : (Fin N → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin N) := (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm
    with hL
  set v : Fin N → EuclideanSpace ℂ (Fin N) := fun j => L (C.col j) with hvdef
  set K : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := Submodule.span ℂ (Set.range v) with hK
  have hrank : C.rank = Module.finrank ℂ K := by
    rw [Matrix.rank_eq_finrank_span_cols, ← LinearEquiv.finrank_map_eq L, ← Submodule.span_image,
      ← Set.range_comp]
    rfl
  set r := Module.finrank ℂ K with hr
  set b := stdOrthonormalBasis ℂ K with hb
  have hvK : ∀ j, v j ∈ K := fun j => Submodule.subset_span ⟨j, rfl⟩
  set p : Fin r → Fin N → ℂ := fun k j => inner ℂ ((b k : K) : EuclideanSpace ℂ (Fin N)) (v j) with hp
  -- expansion of each column in the orthonormal basis
  have hexp : ∀ j, v j = ∑ k, p k j • ((b k : K) : EuclideanSpace ℂ (Fin N)) := by
    intro j
    have h := b.sum_repr' ⟨v j, hvK j⟩
    have h2 := congrArg (fun x : K => (x : EuclideanSpace ℂ (Fin N))) h
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at h2
    exact h2.symm
  have hentry : ∀ i j, C i j = (v j).ofLp i := by
    intro i j; rfl
  -- trace as a double sum
  have htr : C.trace = ∑ k, ∑ j, p k j * ((b k : K) : EuclideanSpace ℂ (Fin N)).ofLp j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, hentry, hexp j]
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
  set X : Fin r → ℝ := fun k => ∑ j, ‖p k j‖ * ‖((b k : K) : EuclideanSpace ℂ (Fin N)).ofLp j‖
    with hX
  have hnorm : ‖C.trace‖ ≤ ∑ k, X k := by
    rw [htr]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul, hX]
  have hunit : ∀ k, ∑ j, ‖((b k : K) : EuclideanSpace ℂ (Fin N)).ofLp j‖ ^ 2 = 1 := by
    intro k
    rw [← EuclideanSpace.norm_sq_eq, ← Submodule.coe_norm, b.orthonormal.1 k, one_pow]
  have hXk : ∀ k, X k ^ 2 ≤ ∑ j, ‖p k j‖ ^ 2 := by
    intro k
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖p k j‖)
      (fun j => ‖((b k : K) : EuclideanSpace ℂ (Fin N)).ofLp j‖)
    rw [hunit k, mul_one] at this
    exact this
  have hpars : ∀ j, ∑ k, ‖p k j‖ ^ 2 = ‖v j‖ ^ 2 := by
    intro j
    have := b.sum_sq_norm_inner_right ⟨v j, hvK j⟩
    simpa [Submodule.coe_inner, Submodule.coe_norm] using this
  have hfrob : ∑ j, ‖v j‖ ^ 2 = frobSq C := by
    rw [frobSq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hsum : (∑ k, X k) ^ 2 ≤ (r : ℝ) * ∑ k, X k ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin r => (1 : ℝ)) X
    simpa using this
  have hX0 : 0 ≤ ‖C.trace‖ := norm_nonneg _
  calc ‖C.trace‖ ^ 2 ≤ (∑ k, X k) ^ 2 := pow_le_pow_left₀ hX0 hnorm 2
    _ ≤ (r : ℝ) * ∑ k, X k ^ 2 := hsum
    _ ≤ (r : ℝ) * ∑ k, ∑ j, ‖p k j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hXk k) (Nat.cast_nonneg _)
    _ = (C.rank : ℝ) * frobSq C := by
        rw [Finset.sum_comm, ← hfrob, hrank]
        congr 1
        exact Finset.sum_congr rfl fun j _ => hpars j

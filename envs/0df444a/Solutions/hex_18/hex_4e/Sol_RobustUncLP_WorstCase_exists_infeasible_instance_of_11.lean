-- Prove2me | solution 1 for RobustUncLP.WorstCase.exists_infeasible_instance_of_11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T02:53:07.489309+00:00
-- url     : https://prove2.me/submissions/3a2f9238-6b31-451b-9198-b4b86e62fcac

import Mathlib
import Definitions.hex_99.hex_88.Def_RobustUncLP_WorstCase_Setting
open Matrix
open RobustUncLP.WorstCase

theorem solution {m n N : ℕ}
    (U : Set (Matrix (Fin m) (Fin n) ℝ)) (f : Fin n → ℝ)
    (hconv : Convex ℝ U) (hcw : IsConstraintWise U)
    (hN : 0 < N) (A : Fin N → Matrix (Fin m) (Fin n) ℝ) (hA : ∀ p, A p ∈ U)
    (lam : Fin m → Fin N → ℝ) (μ : ℝ) (hlam : ∀ i p, 0 ≤ lam i p) (hμ : 0 < μ)
    (h11 : (∑ i, ∑ p, lam i p • A p i) + μ • f = 0) :
    ∃ A' ∈ U, instFeas f A' = ∅ := by
  classical
  set s : Fin m → ℝ := fun i => ∑ p, lam i p with hs
  have hs0 : ∀ i, 0 ≤ s i := fun i => Finset.sum_nonneg (fun p _ => hlam i p)
  have hrowconv : ∀ i, Convex ℝ (rowProj U i) := by
    intro i
    have := hconv.linear_image (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) i)
    exact this
  let r : Fin m → (Fin n → ℝ) := fun i =>
    if s i = 0 then A ⟨0, hN⟩ i else ∑ p, (lam i p / s i) • A p i
  have hr : ∀ i, r i ∈ rowProj U i := by
    intro i
    by_cases h : s i = 0
    · simp only [r, h, if_true]
      exact ⟨A ⟨0, hN⟩, hA _, rfl⟩
    · simp only [r, h, if_false]
      have hpos : 0 < s i := lt_of_le_of_ne (hs0 i) (Ne.symm h)
      refine (hrowconv i).sum_mem (fun p _ => div_nonneg (hlam i p) hpos.le) ?_ (fun p _ => ⟨A p, hA p, rfl⟩)
      rw [← Finset.sum_div]; exact div_self h
  refine ⟨Matrix.of r, hcw (fun i => hr i), ?_⟩
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨hx1, hx2⟩
  have key : ∀ i, s i * ((Matrix.of r) *ᵥ x) i = ∑ p, lam i p * (A p i ⬝ᵥ x) := by
    intro i
    by_cases h : s i = 0
    · have : ∀ p, lam i p = 0 := by
        intro p
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => hlam i p)).1 h p (Finset.mem_univ p)
        exact this
      simp [h, this]
    · have e : ((Matrix.of r) *ᵥ x) i = r i ⬝ᵥ x := rfl
      rw [e]
      simp only [r, h, if_false, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun j _ => ?_))
      field_simp
  have hsum : ∑ i, s i * ((Matrix.of r) *ᵥ x) i = -μ := by
    simp only [key]
    have h2 := congrArg (fun v => v ⬝ᵥ x) h11
    simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul, hx2, mul_one] at h2
    have h3 : (∑ i, ∑ p, lam i p • A p i) ⬝ᵥ x = ∑ i, ∑ p, lam i p * (A p i ⬝ᵥ x) := by
      simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [h3] at h2
    linarith
  have hnn : 0 ≤ ∑ i, s i * ((Matrix.of r) *ᵥ x) i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hs0 i) (hx1 i))
  linarith

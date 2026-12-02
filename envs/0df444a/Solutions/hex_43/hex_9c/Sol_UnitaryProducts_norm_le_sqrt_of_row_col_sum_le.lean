-- Prove2me | solution 1 for UnitaryProducts.norm_le_sqrt_of_row_col_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:06:39.29551+00:00
-- url     : https://prove2.me/submissions/c4d47b72-8078-422f-a228-65d6c13c8b3c

module
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
public import Definitions.hex_95.hex_c1.Def_UnitaryProducts_Evolution_Exponential
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator NNReal
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {A : 𝕄} {r c : ℝ} (hr : ∀ i, ∑ j, ‖A i j‖ ≤ r)
    (hc : ∀ j, ∑ i, ‖A i j‖ ≤ c) : ‖A‖ ≤ √(r * c) := by
  -- The empty matrix (d = 0) is 0; otherwise r, c ≥ 0 since they bound sums of norms.
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim A 0]
  have hr0 : 0 ≤ r := (sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hr ⟨0, hd⟩)
  have hc0 : 0 ≤ c := (sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hc ⟨0, hd⟩)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  -- Row estimate: |(Ax)_i|² ≤ (∑_j |A_ij|)(∑_j |A_ij| |x_j|²) ≤ r ∑_j |A_ij| |x_j|².
  have hrow : ∀ i, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A x) i‖ ^ 2
      ≤ r * ∑ j, ‖A i j‖ * ‖x j‖ ^ 2 := by
    intro i
    have h1 : ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A x) i‖ ≤ ∑ j, ‖A i j‖ * ‖x j‖ := by
      calc _ = ‖∑ j, A i j * x j‖ := by simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ j, ‖A i j * x j‖ := norm_sum_le _ _
        _ = _ := by simp
    calc _ ≤ (∑ j, ‖A i j‖ * ‖x j‖) ^ 2 := by gcongr
      _ ≤ (∑ j, ‖A i j‖) * ∑ j, ‖A i j‖ * ‖x j‖ ^ 2 :=
          sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun _ _ ↦ norm_nonneg _)
            (fun _ _ ↦ by positivity) fun _ _ ↦ by ring
      _ ≤ r * ∑ j, ‖A i j‖ * ‖x j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hr i) (sum_nonneg fun _ _ ↦ by positivity)
  -- Sum over rows and exchange the sums: ‖Ax‖² ≤ r ∑_j (∑_i |A_ij|) |x_j|² ≤ r c ‖x‖².
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero,
    EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (mul_nonneg hr0 hc0),
      EuclideanSpace.norm_sq_eq]
  calc ∑ i, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A x) i‖ ^ 2
      ≤ ∑ i, r * ∑ j, ‖A i j‖ * ‖x j‖ ^ 2 := sum_le_sum fun i _ ↦ hrow i
    _ = r * ∑ j, (∑ i, ‖A i j‖) * ‖x j‖ ^ 2 := by
        rw [← mul_sum, sum_comm]; simp only [sum_mul]
    _ ≤ r * ∑ j, c * ‖x j‖ ^ 2 := by gcongr with j; exact hc j
    _ = r * c * ∑ j, ‖x j‖ ^ 2 := by rw [← mul_sum]; ring
end UnitaryProducts

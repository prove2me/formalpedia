-- Prove2me | solution 1 for UnitaryProducts.sum_norm_row_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:06:49.450487+00:00
-- url     : https://prove2.me/submissions/bf82ddb5-f392-47c2-8f6a-5dfb44dc6a59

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
theorem _root_.solution {A : 𝕄} {s : ℕ} {c : ℝ} (hs : RowSparse s A) (hc : ∀ i j, ‖A i j‖ ≤ c)
    (i : Fin d) : ∑ j, ‖A i j‖ ≤ s * c := by
  have hc0 : ∀ j, 0 ≤ c := fun j ↦ (norm_nonneg _).trans (hc i j)
  rw [← sum_filter_add_sum_filter_not univ (fun j ↦ A i j ≠ 0)]
  have hzero : ∑ j ∈ {j | ¬A i j ≠ 0}, ‖A i j‖ = 0 :=
    sum_eq_zero fun j hj ↦ by simp only [mem_filter, not_not] at hj; simp [hj.2]
  rw [hzero, add_zero]
  calc _ ≤ ∑ j ∈ {j | A i j ≠ 0}, c := sum_le_sum fun j _ ↦ hc i j
    _ = #{j | A i j ≠ 0} * c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ s * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hs i) (hc0 i)
end UnitaryProducts

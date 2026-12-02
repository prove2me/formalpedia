-- Prove2me | solution 1 for UnitaryProducts.norm_le_maxRowSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:07:36.408371+00:00
-- url     : https://prove2.me/submissions/318f8049-dd92-4048-97c5-4940146b096b

module
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
public import Definitions.hex_95.hex_c1.Def_UnitaryProducts_Evolution_Exponential
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Theorems.hex_43.hex_9c.Thm_UnitaryProducts_norm_le_sqrt_of_row_col_sum_le

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator NNReal
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) : ‖A‖ ≤ maxRowSum A := by
  have hrow : ∀ i, ∑ j, ‖A i j‖ ≤ (maxRowSum A : ℝ) := fun i ↦ by
    simpa only [maxRowSum, NNReal.coe_sum, coe_nnnorm] using
      (NNReal.coe_le_coe.mpr (le_sup (f := fun i ↦ ∑ j, ‖A i j‖₊) (mem_univ i)))
  calc
    ‖A‖ ≤ √((maxRowSum A : ℝ) * maxRowSum A) :=
      norm_le_sqrt_of_row_col_sum_le hrow fun j ↦ by
        simpa only [← hA.apply j _, norm_star] using hrow j
    _ = maxRowSum A := Real.sqrt_mul_self (maxRowSum A).coe_nonneg
end UnitaryProducts

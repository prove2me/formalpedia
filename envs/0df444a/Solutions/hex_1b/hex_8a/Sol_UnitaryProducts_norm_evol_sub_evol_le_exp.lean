-- Prove2me | solution 1 for UnitaryProducts.norm_evol_sub_evol_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:17:53.869189+00:00
-- url     : https://prove2.me/submissions/a8d9c062-7111-4dd9-b091-5f174de07a2e

module
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Theorems.hex_ac.hex_44.Thm_UnitaryProducts_norm_exp_sub_exp_le


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open scoped Real
open NormedSpace Complex Set MeasureTheory UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (A B : 𝕄) {v : ℝ} (hv : |v| ≤ 1) :
    ‖evol A v - evol B v‖ ≤ |v| * ‖A - B‖ * Real.exp (max ‖A‖ ‖B‖) := by
  have hkey := norm_exp_sub_exp_le (v • (-I • A)) (v • (-I • B))
  have h1 : ‖v • (-I • A) - v • (-I • B)‖ = |v| * ‖A - B‖ := by
    rw [← smul_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, norm_smul, norm_neg,
      Complex.norm_I, one_mul]
  have h2 : ∀ X : 𝕄, ‖v • (-I • X)‖ ≤ ‖X‖ := by
    intro X
    rw [norm_smul, Real.norm_eq_abs, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg X) hv
  rw [evol, evol]
  refine hkey.trans ?_
  rw [h1]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (max_le_max (h2 A) (h2 B)))
    (by positivity)
end UnitaryProducts

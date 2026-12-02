-- Prove2me | solution 1 for UnitaryProducts.norm_exp_smul_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:06:35.282158+00:00
-- url     : https://prove2.me/submissions/77583dbc-d71e-4fe8-9382-5259d2e25b04

module
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_95.hex_c1.Def_UnitaryProducts_Evolution_Exponential
public import Theorems.hex_71.hex_01.Thm_UnitaryProducts_norm_le_one_of_star_mul_self


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (X : 𝕄) {s : ℝ} (hs : 0 ≤ s) : ‖exp (s • X)‖ ≤ Real.exp (s * ‖X‖) := by
  have h1 : ‖exp ((0 : ℝ) • X)‖ ≤ 1 := by
    rw [zero_smul, exp_zero]; exact norm_le_one_of_star_mul_self (by simp)
  simpa [gronwallBound_ε0, mul_comm] using norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun u : ℝ ↦ exp (u • X)) (f' := fun u ↦ X * exp (u • X)) (δ := 1) (K := ‖X‖) (ε := 0)
    (a := 0) (b := s)
    (fun u _ ↦ (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X u).hasDerivWithinAt) h1
    (fun u _ ↦ by simpa using norm_mul_le X (exp (u • X))) s ⟨hs, le_rfl⟩
end UnitaryProducts

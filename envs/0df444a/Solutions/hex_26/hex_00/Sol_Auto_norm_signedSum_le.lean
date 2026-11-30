-- Prove2me | solution 1 for Auto.norm_signedSum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:26:44.219569+00:00
-- url     : https://prove2.me/submissions/782f9a91-a819-442f-a154-91dbe6c66afe

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_3a.hex_0e.Thm_Auto_norm_eZ
public import Theorems.hex_ae.hex_1e.Thm_Auto_signedSum_eq_integral

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
omit [MeasurableSpace α]
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (m : Fin N) (x : α) :
    ‖signedSum f m x‖
      ≤ ∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ := by
  rw [signedSum_eq_integral, norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans_eq ?_
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [norm_mul, norm_mul, norm_eZ, mul_one, Complex.norm_real, Real.norm_eq_abs]
end Auto

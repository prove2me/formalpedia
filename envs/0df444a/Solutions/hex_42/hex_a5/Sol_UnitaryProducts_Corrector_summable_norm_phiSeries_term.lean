-- Prove2me | solution 1 for UnitaryProducts.Corrector.summable_norm_phiSeries_term
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:15:13.553844+00:00
-- url     : https://prove2.me/submissions/6539bd42-0830-46c7-9976-08aafae802ae

module
public import Mathlib
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
omit [CompleteSpace A]
namespace UnitaryProducts.Corrector
theorem _root_.solution (a : A) :
    Summable (fun n : ℕ ↦ ‖((Nat.factorial (n + 1) : ℂ)⁻¹) • a ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial ‖a‖)
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le n.le_succ))
    (norm_pow_le a n) (norm_nonneg _) (by positivity)
end UnitaryProducts.Corrector

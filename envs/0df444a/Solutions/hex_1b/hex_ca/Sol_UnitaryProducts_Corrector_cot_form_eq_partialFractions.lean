-- Prove2me | solution 1 for UnitaryProducts.Corrector.cot_form_eq_partialFractions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:08:38.785256+00:00
-- url     : https://prove2.me/submissions/218c2253-1470-4350-92c7-3214fa6b2390

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
section
@[expose] public section
open Real
open scoped BigOperators
noncomputable section
namespace UnitaryProducts.Corrector
private theorem partialFractions_real_cot_series {z : ℝ} (hz : ∀ n : ℤ, z ≠ n) :
    π * Real.cot (π*z) = 1/z + ∑' n : ℕ+, (1/(z-n)+1/(z+n)) := by
  have hc : (z : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    exact hz n (by exact_mod_cast hn.symm)
  apply Complex.ofReal_injective
  convert cot_series_rep hc using 1 <;>
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_tsum,
      Real.cot_eq_cos_div_sin, Complex.cot, Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.ofReal_natCast]
end UnitaryProducts.Corrector
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution {x : ℝ} (hx : ∀ n : ℤ, x ≠ 2*π*n) :
    (1 - (x / 2) * Real.cot (x / 2)) / x ^ 2 = ∑' n : ℕ+, 2/(4*π^2*(n : ℝ)^2-x^2) := by
  have hx0 : x ≠ 0 := by simpa using hx 0
  have hp : 2*π ≠ 0 := mul_ne_zero (by norm_num) pi_ne_zero
  let z := x/(2*π)
  have hz : ∀ n : ℤ, z ≠ n := fun n hn ↦
    hx n (by simpa only [mul_comm] using (div_eq_iff hp).mp hn)
  have hz0 : z ≠ 0 := div_ne_zero hx0 hp
  have hc := partialFractions_real_cot_series hz
  have ht (n : ℕ+) : -(1/(z-n)+1/(z+n))/(2*π*x) =
      2/(4*π^2*(n : ℝ)^2-x^2) := by
    have hm : z-(n : ℝ) ≠ 0 := sub_ne_zero.mpr (hz (n : ℕ))
    have ha : z+(n : ℝ) ≠ 0 := fun he ↦
      hz (-(n : ℤ)) (by push_cast; exact eq_neg_of_add_eq_zero_left he)
    have he : 4*π^2*(n : ℝ)^2-x^2 = -(2*π)^2*(z-n)*(z+n) := by
      dsimp [z]
      field_simp
      ; ring
    have hxe : x = 2*π*z := by dsimp [z]; field_simp
    rw [he, hxe]
    field_simp [hm, ha, hz0, pi_ne_zero]
    ; ring
  rw [← tsum_congr ht, tsum_div_const, tsum_neg,
    (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hc.symm)), show π*z=x/2 by dsimp [z]; field_simp]
  dsimp [z]; field_simp
  ; ring
end UnitaryProducts.Corrector

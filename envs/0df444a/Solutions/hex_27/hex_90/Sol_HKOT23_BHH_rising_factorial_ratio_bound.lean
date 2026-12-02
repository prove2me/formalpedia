-- Prove2me | solution 1 for HKOT23.BHH.rising_factorial_ratio_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:34.34073+00:00
-- url     : https://prove2.me/submissions/c45ae700-cddd-4107-bee2-8c77548993ba

import Mathlib
section
set_option autoImplicit false

namespace HKOT23.BHH

theorem finite_index_sum_le_half_square (r : ℕ) :
    (∑ j : Fin r,((j:ℕ):ℝ)) ≤ (r:ℝ)^2/2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ]
    nlinarith



end HKOT23.BHH

end
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution (D : ℝ) (hD : 0 < D) (r : ℕ)
    (hr : (r:ℝ)^2 ≤ D) :
    (∏ j : Fin r,(D+((j:ℕ):ℝ)))/D^r ≤ 1+(r:ℝ)^2/D := by
  let x := (r:ℝ)^2/(2*D)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hxhalf : x ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*D)).mpr
    linarith
  have hsum : (∑ j : Fin r,((j:ℕ):ℝ)/D) ≤ x := by
    rw [← Finset.sum_div]
    apply (div_le_iff₀ hD).mpr
    have hs := HKOT23.BHH.finite_index_sum_le_half_square r
    have hx : x*D=(r:ℝ)^2/2 := by dsimp [x]; field_simp
    rw [hx]
    exact hs
  have he : (∏ j : Fin r,(D+((j:ℕ):ℝ)))/D^r=
      ∏ j : Fin r,(1+((j:ℕ):ℝ)/D) := by
    symm
    calc
      _ = ∏ j : Fin r,(D+((j:ℕ):ℝ))/D := by
        apply Finset.prod_congr rfl
        intro j _
        field_simp
      _ = _ := by rw [Finset.prod_div_distrib]; simp
  rw [he]
  calc
    _ ≤ ∏ j : Fin r,Real.exp (((j:ℕ):ℝ)/D) := by
      apply Finset.prod_le_prod
      · intro j _; positivity
      · intro j _; linarith [Real.add_one_le_exp (((j:ℕ):ℝ)/D)]
    _ = Real.exp (∑ j : Fin r,((j:ℕ):ℝ)/D) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp x := Real.exp_le_exp.mpr hsum
    _ ≤ 1/(1-x) := Real.exp_bound_div_one_sub_of_interval hx0 (by linarith)
    _ ≤ 1+2*x := by
      apply (div_le_iff₀ (by linarith : (0:ℝ) < 1-x)).mpr
      have hh : 0 ≤ x*(1-2*x) := mul_nonneg hx0 (by linarith)
      nlinarith
    _ = 1+(r:ℝ)^2/D := by dsimp [x]; ring

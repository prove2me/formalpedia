-- Prove2me | solution 1 for Kyprianou.Ch05.dyadicIncreasingPowerBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:56:26.753926+00:00
-- url     : https://prove2.me/submissions/8ec3582c-9270-4a83-a6b1-633ebdaf6b73

import Mathlib
open Set
set_option autoImplicit false

/-- Iterate the doubling estimate and locate the argument between dyadic powers. -/
theorem solution (F : Real → Real) (A p x y : Real)
    (hA : 0 < A) (hp : 0 ≤ p) (hx : A ≤ x) (hy : 1 ≤ y)
    (hF : ∀ z : Real, A ≤ z → 0 ≤ F z)
    (hm : MonotoneOn F (Ici A))
    (hd : ∀ z : Real, A ≤ z → F (2*z) ≤ (2:Real)^p * F z) :
    F (y*x) ≤ (2*y)^p * F x := by
  have hx0 : 0 < x := hA.trans_le hx
  have hpow (n : Nat) : 1 ≤ (2:Real)^n := one_le_pow₀ (by norm_num)
  have hdom (n : Nat) : A ≤ (2:Real)^n*x :=
    hx.trans (by nlinarith [hpow n])
  have hiter (n : Nat) : F ((2:Real)^n*x) ≤ ((2:Real)^n)^p * F x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,Real.mul_rpow (by norm_num : (0:Real) ≤ 2)
        (by positivity : (0:Real) ≤ 2^n),mul_assoc]
      exact (hd _ (hdom n)).trans
        (mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg (by norm_num) _))
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near hy (show (1:Real) < 2 by norm_num)
  have hxy : A ≤ y*x := hx.trans (by nlinarith)
  have hupper : (2:Real)^(n+1) ≤ 2*y := by rw [pow_succ']; linarith
  calc
    F (y*x) ≤ F ((2:Real)^(n+1)*x) :=
      hm hxy (hdom _) (mul_le_mul_of_nonneg_right hn'.le hx0.le)
    _ ≤ ((2:Real)^(n+1))^p * F x := hiter _
    _ ≤ (2*y)^p * F x := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hupper hp) (hF x hx)

-- Prove2me | solution 1 for ssc_d1_depth_work
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:34.123842+00:00
-- url     : https://prove2.me/submissions/aeee80b6-ac1e-49d5-83d5-c80efdc3037a

import Definitions.hex_d8.hex_0b.Def_SscParameters
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


theorem solution (s L d M C : ℕ) (large : 0<L)
    (active : 0<Ssc.D1.phaseWidth L d) (shrink : M*8^d≤C*s) :
    (M:ℝ)/Real.sqrt (Ssc.D1.phaseWidth L d) ≤
      Real.sqrt (2*(Ssc.D1.taperDenominator:ℝ)) * C * ((s:ℝ)/Real.sqrt L) *
        (Real.sqrt 2/8)^d := by
  let K := Ssc.D1.taperDenominator
  let u := Ssc.D1.phaseWidth L d
  have Kpos : 0<K := by decide
  have Bpos : 0<K*2^d := Nat.mul_pos Kpos (Nat.two_pow_pos _)
  have upper : L≤(2*K)*(2^d)*u := by
    have less := Nat.lt_mul_div_succ L Bpos
    change L<(K*2^d)*(u+1) at less
    calc
      L ≤ (K*2^d)*(u+1) := less.le
      _ ≤ (K*2^d)*(u+u) := Nat.mul_le_mul_left _ (by change 0<u at active; omega)
      _ = _ := by ring
  have rootPos : 0<Real.sqrt (u:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast active)
  have Lpos : 0<Real.sqrt (L:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast large)
  have width : (L:ℝ) ≤ ((2:ℝ)*K)*2^d*u := by exact_mod_cast upper
  have roots := Real.sqrt_le_sqrt width
  have rootPow (n : ℕ) : Real.sqrt ((2:ℝ)^n)=(Real.sqrt 2)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),rootPow] at roots
  have size : (M:ℝ)*8^d≤C*s := by exact_mod_cast shrink
  have scaled := mul_le_mul size roots (Real.sqrt_nonneg _) (show (0:ℝ)≤C*s by positivity)
  let denom := Real.sqrt (u:ℝ)*Real.sqrt (L:ℝ)*(8:ℝ)^d
  have denPos : 0<denom := by dsimp [denom]; positivity
  change (M:ℝ)/Real.sqrt (u:ℝ) ≤ _
  calc
    _ = (M*(8:ℝ)^d*Real.sqrt L)/denom := by
      dsimp [denom]; field_simp [rootPos.ne',Lpos.ne']
    _ ≤ ((C:ℝ)*s*(Real.sqrt (2*K)*(Real.sqrt 2)^d*Real.sqrt u))/denom :=
      div_le_div_of_nonneg_right scaled denPos.le
    _ = _ := by
      dsimp [denom,K]
      rw [div_pow]
      field_simp [rootPos.ne',Lpos.ne']

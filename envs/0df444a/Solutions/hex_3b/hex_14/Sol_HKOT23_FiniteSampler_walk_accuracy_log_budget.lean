-- Prove2me | solution 1 for HKOT23.FiniteSampler.walk_accuracy_log_budget
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:37:24.52771+00:00
-- url     : https://prove2.me/submissions/18bca50f-6897-42db-bad4-fd89901d7807

import Mathlib

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

theorem solution (A : ℝ) (hA : 1 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ (b m : ℕ) (τ : ℝ), 0 < τ → τ ≤ 1/2 →
      0 < m → (m : ℝ) ≤ A*(2:ℝ)^b/τ →
      let d : ℝ := (2:ℝ)^b
      let r := Real.sqrt τ/2000
      let p := ⌈204*(Real.log d+1)⌉₊
      let lam := (((1/d^100)/2)*r^(2*p))/((d+1+(m:ℝ)*d^2)^(2*p)*(m:ℝ)*Real.sqrt d)
      0 < lam ∧ lam ≤ 1 ∧ Real.log (1/lam) ≤ B*(b+1:ℝ)^2*(1+Real.log (1/τ)) := by
  let c := Real.log A + Real.log 3 + Real.log 2000 + 10
  have hc : 10 ≤ c := by
    have a := Real.log_nonneg hA
    have b := Real.log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
    have d := Real.log_nonneg (show (1:ℝ) ≤ 2000 by norm_num)
    dsimp [c]
    linarith
  refine ⟨1400*c,by positivity,?_⟩
  intro b m τ hτ hτ' hm hm'
  dsimp only
  let d := (2:ℝ)^b
  let r := Real.sqrt τ/2000
  let p := ⌈204*(Real.log d+1)⌉₊
  let X := d+1+(m:ℝ)*d^2
  let lam := (((1/d^100)/2)*r^(2*p))/(X^(2*p)*(m:ℝ)*Real.sqrt d)
  let t := Real.log (1/τ)
  let x := (b:ℝ)+1
  change 0 < lam ∧ lam ≤ 1 ∧ Real.log (1/lam) ≤ (1400*c)*x^2*(1+t)
  have ht : 0 ≤ t := Real.log_nonneg ((le_div_iff₀ hτ).mpr (by linarith))
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) b]
  have hd : 1 ≤ d := one_le_pow₀ (by norm_num)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := by
    have H := Real.sqrt_le_sqrt (show τ ≤ 1 by linarith)
    rw [Real.sqrt_one] at H
    dsimp [r]
    linarith
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hsqrt : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt hd
  have hX : 1 ≤ X := by dsimp [X]; nlinarith
  have hLam : 0 < lam := by positivity
  refine ⟨hLam,?_,?_⟩
  · have H : 1 ≤ X^(2*p)*(m:ℝ)*Real.sqrt d :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX) hm₁) hsqrt
    have H' : (1/d^100/2)*r^(2*p) ≤ 1 := by
      have hInv : 1/d^100 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using one_le_pow₀ (n:=100) hd)
      exact mul_le_one₀ (by linarith) (pow_nonneg hr.le _) (pow_le_one₀ hr.le hr₁)
    exact (div_le_iff₀ (show 0 < X^(2*p)*(m:ℝ)*Real.sqrt d by positivity)).mpr (by linarith)
  have hdlog : 0 ≤ Real.log d := Real.log_nonneg hd
  have hlog2 : Real.log 2 ≤ 1 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at H ⊢
    exact H
  have hdlog' : Real.log d ≤ (b:ℝ) := by
    rw [show d=(2:ℝ)^b from rfl,Real.log_pow]
    simpa using mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg b)
  have hp : (p:ℝ) ≤ 205*x := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ 204*(Real.log d+1) by positivity)
    dsimp [p,x] at *
    linarith
  have hmLog : Real.log (m:ℝ) ≤ Real.log A + Real.log d + t := by
    have H := Real.log_le_log (show (0:ℝ) < (m:ℝ) by positivity) hm'
    rw [Real.log_div (by positivity) hτ.ne',Real.log_mul (by positivity) (by positivity)] at H
    have htLog : t = -Real.log τ := by dsimp [t]; rw [one_div,Real.log_inv]
    rw [htLog,← sub_eq_add_neg]
    exact H
  have hrLog : -Real.log r = Real.log 2000 + t/2 := by
    dsimp [r,t]
    rw [Real.log_div (by positivity) (by norm_num),Real.log_sqrt hτ.le,one_div,Real.log_inv]
    ring
  have hXupper : X ≤ 3*(m:ℝ)*d^2 := by
    have h₁ : d ≤ d^2 := by nlinarith
    have h₂ : d^2 ≤ (m:ℝ)*d^2 := le_mul_of_one_le_left (sq_nonneg d) hm₁
    dsimp [X]
    linarith
  have hXLog : Real.log X ≤ Real.log 3 + Real.log (m:ℝ)+2*Real.log d := by
    have H := Real.log_le_log (show 0 < X by positivity) hXupper
    rwa [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Nat.cast_ofNat] at H
  have hFormula : Real.log (1/lam) =
      100*Real.log d + Real.log 2 + (2*(p:ℝ))*(Real.log X-Real.log r)
        + Real.log (m:ℝ) + Real.log d/2 := by
    dsimp only [lam]
    rw [one_div,Real.log_inv,Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
      Real.log_div (by norm_num) (by positivity),Real.log_one,
      Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,Real.log_sqrt (by positivity)]
    rw [show Real.log d = b*Real.log 2 by simp [d,Real.log_pow]]
    push_cast
    ring
  have hc' : Real.log A + Real.log 3 + Real.log 2000 + 10 = c := rfl
  have b0 : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
  have hx' : (b:ℝ) + 1 = x := rfl
  have hBase : Real.log X-Real.log r ≤ c+3*x+2*t := by linarith
  have hBase' : c+3*x+2*t ≤ 2*c*x*(1+t) := by
    have H := mul_nonneg (show 0 ≤ c-5 by linarith) (show 0 ≤ x-1 by linarith)
    have H' := mul_nonneg (show 0 ≤ c*x-1 by nlinarith) ht
    nlinarith
  have hRest : 100*Real.log d+Real.log 2+Real.log (m:ℝ)+Real.log d/2 ≤ 200*c*x^2*(1+t) := by
    have hA' : Real.log A ≤ c := by
      linarith [Real.log_nonneg (show (1:ℝ) ≤ 3 by norm_num),Real.log_nonneg (show (1:ℝ) ≤ 2000 by norm_num)]
    have H : c*x^2 ≥ c*x := by
      have H := mul_nonneg (show 0 ≤ c*x by positivity) (show 0 ≤ x-1 by linarith)
      nlinarith
    have H' : c*x^2*t ≥ t := by
      have H := mul_nonneg (show 0 ≤ c*x^2-1 by nlinarith) ht
      linarith
    have H'' : c*x ≥ 10*x := mul_le_mul_of_nonneg_right hc (by linarith)
    nlinarith
  have HB : (2*(p:ℝ))*(Real.log X-Real.log r) ≤ 820*c*x^2*(1+t) := by
    calc
      _ ≤ (2*(p:ℝ))*(2*c*x*(1+t)) :=
        mul_le_mul_of_nonneg_left (hBase.trans hBase') (by positivity)
      _ ≤ (2*(205*x))*(2*c*x*(1+t)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  rw [hFormula]
  have H : 0 ≤ c*x^2*(1+t) := by positivity
  linarith

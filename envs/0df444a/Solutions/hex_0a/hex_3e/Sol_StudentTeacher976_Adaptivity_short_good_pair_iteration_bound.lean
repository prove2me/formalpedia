-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.short_good_pair_iteration_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:02:05.981655+00:00
-- url     : https://prove2.me/submissions/db1bf083-893a-44be-92b0-e763dda6409c

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

private theorem short_ratio_pow_le_half (k : ℕ) (hk : 1 < k) :
    (((k : ℝ) - 1) / k) ^ (k - 1) ≤ (1 / 2 : ℝ) := by
  have hkreal : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkbig : (1 : ℝ) < k := by exact_mod_cast hk
  let a : ℝ := 1 / ((k : ℝ) - 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ a by linarith) (k - 1)
  have hka : ((k - 1 : ℕ) : ℝ) * a = 1 := by
    rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one]
    dsimp [a]
    field_simp [sub_ne_zero.mpr (ne_of_gt hkbig)]
  rw [hka] at hbern
  have hbig : (2 : ℝ) ≤ (1 + a) ^ (k - 1) := by linarith
  have hmul : (((k : ℝ) - 1) / k) * (1 + a) = 1 := by
    dsimp [a]
    field_simp [ne_of_gt hkreal,sub_ne_zero.mpr (ne_of_gt hkbig)] <;> ring
  have hp := congrArg (fun x : ℝ => x ^ (k - 1)) hmul
  rw [mul_pow,one_pow] at hp
  have hnon : 0 ≤ (((k : ℝ) - 1) / k) ^ (k - 1) := by positivity
  nlinarith

private theorem recurrence_stays_small (k : ℕ) (hk : 0 < k) (N : ℕ → ℕ)
    (hstep : ∀ t,k * N (t+1) ≤ (k-1) * N t + (k-1)) (t : ℕ) (h : N t < k) :
    N (t+1) < k := by
  have hkm : k-1+1=k := by omega
  have hp : N t≤k-1 := by omega
  have hm := Nat.mul_le_mul_left (k-1) hp
  have hs := hstep t
  by_contra hn
  have hnext : k≤N (t+1) := by omega
  have hm' := Nat.mul_le_mul_left k hnext
  nlinarith

theorem solution (n k : ℕ) (hk : 0 < k) (N : ℕ → ℕ)
    (hN : N 0 ≤ 2 ^ n)
    (hstep : ∀ t,k * N (t+1) ≤ (k-1) * N t + (k-1)) :
    N (max 1 ((k-1)*n)) < k := by
  by_cases hk1 : k=1
  · have hs := hstep 0
    simpa [hk1] using Nat.lt_succ_of_le (show N 1≤0 by simpa [hk1] using hs)
  by_cases hsmall : N 0<k
  · have hall : ∀ t,N t<k := by
      intro t
      induction t with
      | zero => exact hsmall
      | succ t ih => exact recurrence_stays_small k hk N hstep t ih
    exact hall _
  have hkbig : 1<k := by omega
  have hnpos : 0<n := by
    by_contra h
    have hn0 : n=0 := by omega
    simp only [hn0,pow_zero] at hN
    omega
  have htpos : 1≤(k-1)*n := Nat.mul_pos (by omega) hnpos
  rw [Nat.max_eq_right htpos]
  let rho : ℝ := ((k : ℝ)-1)/k
  have hkreal : (0 : ℝ)<k := by exact_mod_cast hk
  have hrho : 0≤rho := by
    have hkr : (1 : ℝ)≤k := by exact_mod_cast hk
    exact div_nonneg (by linarith) hkreal.le
  have hfix : rho*((k : ℝ)-1)+rho=(k : ℝ)-1 := by
    dsimp [rho]
    field_simp <;> ring
  have hbound : ∀ t : ℕ,(N t : ℝ)≤rho^t*((N 0 : ℝ)-((k : ℝ)-1))+((k : ℝ)-1) := by
    intro t
    induction t with
    | zero => simp only [pow_zero,one_mul];ring_nf;exact le_rfl
    | succ t ih =>
      have hc : (k : ℝ)*N (t+1)≤((k : ℝ)-1)*N t+((k : ℝ)-1) := by
        have hcast : (k : ℝ)*N (t+1)≤((k-1 : ℕ) : ℝ)*N t+((k-1 : ℕ) : ℝ) := by
          exact_mod_cast hstep t
        simpa [Nat.cast_sub (show 1≤k by omega)] using hcast
      have hrnew : (N (t+1) : ℝ)≤rho*N t+rho := by
        dsimp [rho]
        apply (mul_le_mul_iff_left₀ hkreal).mp
        field_simp at *
        nlinarith
      calc
        (N (t+1) : ℝ)≤rho*N t+rho := hrnew
        _≤rho*(rho^t*((N 0 : ℝ)-((k : ℝ)-1))+((k : ℝ)-1))+rho :=
          add_le_add (mul_le_mul_of_nonneg_left ih hrho) le_rfl
        _=rho^(t+1)*((N 0 : ℝ)-((k : ℝ)-1))+((k : ℝ)-1) := by
          rw [pow_succ,mul_add,add_assoc,hfix]
          ring
  have hbase : rho^(k-1)≤(1/2 : ℝ) := short_ratio_pow_le_half k hkbig
  have hpow : rho^((k-1)*n)≤(1/2 : ℝ)^n := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hrho _) hbase _
  have hNreal : (N 0 : ℝ)≤(2 : ℝ)^n := by exact_mod_cast hN
  have hgapnonneg : 0≤(N 0 : ℝ)-((k : ℝ)-1) := by
    have hNk : k≤N 0 := by omega
    have hNkreal : (k : ℝ)≤N 0 := by exact_mod_cast hNk
    linarith
  have hgaplt : (N 0 : ℝ)-((k : ℝ)-1)<(2 : ℝ)^n := by
    have hkbigreal : (1 : ℝ)<k := by exact_mod_cast hkbig
    linarith
  have hscaled : rho^((k-1)*n)*((N 0 : ℝ)-((k : ℝ)-1))<1 := by
    calc
      rho^((k-1)*n)*((N 0 : ℝ)-((k : ℝ)-1))≤
          (1/2 : ℝ)^n*((N 0 : ℝ)-((k : ℝ)-1)) := mul_le_mul_of_nonneg_right hpow hgapnonneg
      _<(1/2 : ℝ)^n*(2 : ℝ)^n := mul_lt_mul_of_pos_left hgaplt (by positivity)
      _=1 := by rw [div_pow,one_pow];field_simp
  have hlt : (N ((k-1)*n) : ℝ)<k := by have := hbound ((k-1)*n);linarith
  exact_mod_cast hlt

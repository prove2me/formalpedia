-- Prove2me | Definitions.hex_f6.hex_3c.Def_SscHamGrowth
-- name    : SscHamGrowth
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:45:55.715149+00:00
-- url     : https://prove2.me/theorems/f63c4ac7-6e28-5841-98e5-720fb920eb6a
-- title:
--   Growth estimates for the graph algorithm
-- statement:
--   Relate the padded instance scale and its contraction exponent to the claimed exponent in the original vertex count.

import Definitions.hex_dd.hex_64.Def_SscHamWindow

namespace Ssc.HamGrowth

open CoverGrowth HamWindow
noncomputable abbrev ll (n : ℕ) := Real.logb 2 (L n)

theorem parameters {n : ℕ} (hn : 2≤n) (big : 4096≤H n) :
    4≤L n ∧ 1≤ll n ∧ 0<H n ∧ H n≤(P n:ℝ) := by
  have sq : H n^2=L n := Real.sq_sqrt (logNonneg hn)
  have four : 4≤L n := by nlinarith [mul_nonneg (show 0≤H n-4 by linarith) (show 0≤H n by linarith)]
  have log_ : 1≤ll n := (Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)).symm.le.trans (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith : 2≤L n))
  have hl : H n≤L n := by nlinarith [mul_nonneg (show 0≤H n-1 by linarith) (show 0≤H n by linarith)]
  exact ⟨four,log_,by linarith,hl.trans (precision hn).1⟩

theorem monoH {n m : ℕ} (pos : 0<n) (le : n≤m) : H n≤H m :=
  Real.sqrt_le_sqrt (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast pos) (by exact_mod_cast le))

theorem compare {n : ℕ} (hn : 2≤n) (big : 4096≤H n) :
    cspExponent n≤hamExponent n ∧ 1≤hamExponent n := by
  obtain ⟨_,logs,pos,hp⟩ := parameters hn big
  have l2 : 1≤ll n^2 := by nlinarith [sq_nonneg (ll n-1)]
  have h1 : (n:ℝ)/H n≤(n:ℝ)*(ll n)^2/H n := div_le_div_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg n)) pos.le
  have pn : P n≤n := (Nat.le_self_pow (by decide : 2≠0) _).trans (HamWindow.enough hn big)
  have h2 : 1≤(n:ℝ)/H n := (one_le_div pos).2 (hp.trans (by exact_mod_cast pn))
  exact ⟨h1,h2.trans h1⟩

theorem pay {n a c : ℕ} (hn : 2≤n) (big : 4096≤H n) (e : a*P n≤c*n) :
    (a:ℝ)≤(c:ℝ)*hamExponent n := by
  obtain ⟨_,_,pos,hp⟩ := parameters hn big
  have cap : (a:ℝ)*H n≤(c:ℝ)*n := (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg a)).trans (by exact_mod_cast e)
  have bound := (le_div_iff₀ pos).2 cap
  rw [mul_div_assoc] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (compare hn big).1 (Nat.cast_nonneg _))

theorem logPrecision {n N : ℕ} (hn : 2≤n) (big : 4096≤H n) (lo : n≤N) (hi : N≤4*n) :
    (Nat.clog 2 (P N):ℝ)≤4*ll n := by
  obtain ⟨four,logs,pos,_⟩ := parameters hn big
  have positive : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have log4 : Real.logb 2 (4:ℝ)=2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.logb_pow,Real.logb_self_eq_one (by norm_num)];norm_num
  have bound := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by exact_mod_cast (by omega : 0<N)) (show (N:ℝ)≤4*n by exact_mod_cast hi)
  rw [Real.logb_mul (by norm_num) positive.ne',log4] at bound
  change L N≤2+L n at bound
  have prec := (precision (hn.trans lo)).2
  have pn : (P N:ℝ)≤2*L n := by change (P N:ℝ)≤L N+2 at prec;linarith
  have fourP := HamWindow.four (hn.trans lo) (big.trans (monoH (by omega) lo))
  have small := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by exact_mod_cast (by omega : 0<P N)) pn
  rw [Real.logb_mul (by norm_num) (show L n≠0 by linarith),Real.logb_self_eq_one (by norm_num)] at small
  have cl : Nat.clog 2 (P N)≤P (P N) := Nat.clog_monotone 2 (Nat.le_succ _)
  have max_ := (precision (n:=P N) (by omega)).2
  change (P (P N):ℝ)≤L (P N)+2 at max_
  change L (P N)≤1+ll n at small
  have lower : (Nat.clog 2 (P N):ℝ)≤P (P N) := by exact_mod_cast cl
  linarith

theorem child {n N s : ℕ} (hn : 2≤n) (big : 4096≤H n) (lo : n≤N) (hi : N≤4*n) (lower : N≤s)
    (bound : s≤2*(Nat.clog 2 (P N)*(N+(3+4*Nat.clog 2 (P N))*N)+3*N)+N) :
    cspExponent s≤2048*hamExponent n := by
  let t := Nat.clog 2 (P N)
  let l := ll n
  obtain ⟨_,logs,pos,_⟩ := parameters hn big
  have logT : (t:ℝ)≤4*l := logPrecision hn big lo hi
  have l1 : 1≤l := logs
  have eq : 2*(t*(N+(3+4*t)*N)+3*N)+N=(8*t^2+8*t+7)*N := by ring
  rw [eq] at bound
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg t) logT 2
  have coeff : 8*(t:ℝ)^2+8*t+7≤200*l^2 := by nlinarith [sq_nonneg (l-1)]
  have scalar : (s:ℝ)≤(8*(t:ℝ)^2+8*t+7)*N := by exact_mod_cast bound
  have end_ : (s:ℝ)≤2048*((n:ℝ)*l^2) := calc
    _ ≤ (200*l^2)*N := scalar.trans (mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg N))
    _ ≤ (200*l^2)*(4*n) := mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by positivity)
    _ ≤ _ := by nlinarith only [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg l)]
  have mono := monoH (by omega : 0<n) (lo.trans lower)
  change (s:ℝ)/H s≤2048*((n:ℝ)*l^2/H n)
  rw [←mul_div_assoc]
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) pos mono).trans (div_le_div_of_nonneg_right end_ pos.le)

end Ssc.HamGrowth



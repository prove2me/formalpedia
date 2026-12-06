-- Prove2me | Definitions.hex_b1.hex_3c.Def_SscCoverWindow
-- name    : SscCoverWindow
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:34:59.343194+00:00
-- url     : https://prove2.me/theorems/b13cb4a5-0963-5715-b6c0-8b8e97f92eff
-- title:
--   Uniform estimates throughout the Set Cover promise
-- statement:
--   The sparsification branching factor and grouping arities obey the required bounds uniformly for all positive k with epsilon at most one third.

import Definitions.hex_60.hex_22.Def_SscCoverGrowth

namespace Ssc.CoverWindow

open CoverGrowth CoverParameters

structure Bounds (n m k : ℕ) : Prop where
  ellWidth : ((k*ell n:ℕ):ℝ)≤epsilon k n*n
  radixBound : (d n m k:ℝ)≤(12/epsilon k n)^k
  rowFactor : (4*k*d n m k)^10≤groups n
  colFactor : (4*CoverGuess.precision n)^10≤groups n
  guesses : (CoverGuess.width n (groups n):ℝ)≤epsilon k n*n

theorem roundEll {n : ℕ} (hn : 2≤n) (huge : 4096≤H n) :
    (ell n:ℝ)*H n≤n ∧ (n:ℝ)≤3/2*((ell n:ℝ)*H n) := by
  let u := splitter n
  obtain ⟨hu,ub⟩ := splitterBounds hn (by linarith)
  have hp : 0<u := Nat.succ_pos _
  have uz : 0<(u:ℝ) := by exact_mod_cast hp
  have nz : groups n≤n := (show groups n≤(groups n)^2 by simpa using Nat.pow_le_pow_right (n:=groups n) (groupsPos n) (show 1≤2 by decide)).trans (groupBounds hn huge).2.1
  have ten : 10*u≤n := by
    have log := logLinear (show (0:ℝ)<10*u by positivity)
    have lg : Real.logb 2 (10*(u:ℝ))≤300*H n := log.trans (by change (u:ℝ)≤H n+3 at ub; linarith)
    have up := (Real.logb_le_iff_le_rpow (by norm_num) (show (0:ℝ)<10*u by positivity)).1 lg
    have fits := (up.trans (room hn huge)).trans (show (groups n:ℝ)≤n by exact_mod_cast nz)
    exact_mod_cast fits
  have div10 : 10≤n/u := (Nat.le_div_iff_mul_le hp).2 ten
  have eq : ell n=n/u := Nat.max_eq_right (show 1≤n/u by omega)
  have nlo : (ell n:ℝ)*(u:ℝ)≤n := by exact_mod_cast (eq ▸ Nat.div_mul_le_self n u : ell n*u≤n)
  have nhi : (n:ℝ)<(u:ℝ)*((ell n:ℝ)+1) := by exact_mod_cast (eq ▸ Nat.lt_mul_div_succ n hp : n<u*(ell n+1))
  have e10 : (10:ℝ)≤ell n := by exact_mod_cast (eq.symm ▸ div10 : 10≤ell n)
  have extra := mul_le_mul_of_nonneg_right ub (show 0≤(ell n:ℝ)+1 by positivity)
  refine ⟨(mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans nlo,?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr e10) (show 0≤H n-10 by linarith)]

theorem logarithms {n : ℕ} (hn : 2≤n) (huge : 4096≤H n) : (4*CoverGuess.precision n)^10≤groups n := by
  let P := CoverGuess.precision n
  have hsq := Real.sq_sqrt (logNonneg hn)
  change H n^2=L n at hsq
  obtain ⟨low,high⟩ := precision hn
  change (P:ℝ)≤L n+2 at high
  change L n≤(P:ℝ) at low
  have p0 : (0:ℝ)<P := by nlinarith [sq_nonneg (H n-1)]
  have hz : 0<4*(H n) := by linarith
  have bound : (4*(P:ℝ))≤(4*(H n))^2 := by nlinarith
  have log := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (show (0:ℝ)<4*P by positivity) bound
  rw [Real.logb_pow] at log
  have small := logLinear hz
  have l2 : Real.logb 2 ((4*(P:ℝ))^10)≤300*H n := by rw [Real.logb_pow]; push_cast at *;linarith
  have cap := ((Real.logb_le_iff_le_rpow (by norm_num) (show (0:ℝ)<(4*(P:ℝ))^10 by positivity)).1 l2).trans (room hn huge)
  exact_mod_cast cap

theorem guessBound {n k : ℕ} (hn : 2≤n) (hk : 0<k) (huge : 4096≤H n) :
    (CoverGuess.width n (groups n):ℝ)≤epsilon k n*n := by
  let z := groups n
  let P := CoverGuess.precision n
  have col := logarithms hn huge
  have lp : 4*P≤z := (Nat.le_self_pow (by decide : 10≠0) _).trans col
  have zpos : 0<z := groupsPos n
  have small : z≤z^2 := by simpa using Nat.pow_le_pow_right (n:=z) zpos (show 1≤2 by decide)
  have z4 := (groupPowers n).1
  change z^4≤2*(n+1) at z4
  have hh : H n≤(P:ℝ) := by
    have s := Real.sq_sqrt (logNonneg hn)
    change H n^2=L n at s
    refine le_trans ?_ (precision hn).1
    nlinarith [mul_nonneg (show 0≤H n-1 by linarith) (Real.sqrt_nonneg (L n))]
  have cost : 4*(CoverGuess.width n z*P)≤z^4 := by
    have squares := Nat.pow_le_pow_left lp 2
    have y : 8*P^2≤z^2 := by nlinarith
    calc
      _ = 4*((z+z*z)*P*P) := rfl
      _ ≤ 4*((z^2+z^2)*P*P) := by gcongr; simpa [pow_two] using small
      _ = z^2*(8*P^2) := by ring
      _ ≤ z^2*z^2 := Nat.mul_le_mul_left _ y
      _ = _ := by ring
  have paid : CoverGuess.width n z*P≤n := by omega
  have realPaid : (CoverGuess.width n z:ℝ)*P≤n := by exact_mod_cast paid
  rw [epsilon,div_mul_eq_mul_div]
  apply (le_div_iff₀ (show 0<H n by linarith)).2
  exact ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans realPaid).trans
    (by simpa using mul_le_mul_of_nonneg_right (show (1:ℝ)≤k by exact_mod_cast hk) (Nat.cast_nonneg n))

theorem bounds {n m k : ℕ} (hn : 2≤n) (hk : 0<k) (huge : 4096≤H n) (range : epsilon k n≤1/3) : Bounds n m k := by
  let E := epsilon k n
  let F : ℝ := 12/E
  have Hp : 0<H n := by linarith
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have ep : 0<E := div_pos kp Hp
  have ec : E*H n=k := div_mul_cancel₀ _ Hp.ne'
  have kl : (k:ℝ)≤H n := by
    change E≤1/3 at range
    nlinarith [mul_le_mul_of_nonneg_right range Hp.le]
  obtain ⟨fit,wide⟩ := roundEll hn huge
  have cap : ((k*ell n:ℕ):ℝ)≤E*n := by
    push_cast
    calc
      _ = E*((ell n:ℝ)*H n) := by rw [←ec];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left fit ep.le
  have det : 0<k*ell n := Nat.mul_pos hk (ellPos n)
  have till : k*ell n≤n := by
    exact_mod_cast cap.trans (show E*(n:ℝ)≤n by
      have e1 : E≤1 := range.trans (by norm_num)
      simpa using mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg n))
  have ok : feasible n k=true := by simp [feasible,det,till]
  have q0 : 0<radix n k := Nat.succ_pos _
  have rb : (radix n k:ℝ)≤F := by
    let den := k*ell n
    have dp : (0:ℝ)<den := by exact_mod_cast det
    have rem : ((6*n/den:ℕ):ℝ)*den≤6*n := by exact_mod_cast Nat.div_mul_le_self (6*n) den
    have r : (radix n k:ℝ)≤6*(n:ℝ)/den+1 := by
      change ((6*n/den+1:ℕ):ℝ)≤_
      push_cast; linarith [(le_div_iff₀ dp).2 rem]
    have e1 : E≤1 := range.trans (by norm_num)
    have mult : E*((ell n:ℝ)*H n)=(den:ℝ) := by dsimp [den];push_cast;rw [←ec];ring
    have ratio : E*(n:ℝ)≤3/2*(den:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left wide ep.le]
    apply r.trans
    apply (le_div_iff₀ ep).2
    rw [add_mul,div_mul_eq_mul_div,one_mul]
    have quotient : 6*(n:ℝ)*E/(den:ℝ)≤9 := (div_le_iff₀ dp).2 (by nlinarith)
    linarith
  have dBound : (d n m k:ℝ)≤F^k := by rw [d,if_pos ok,Nat.cast_pow];exact pow_le_pow_left₀ (Nat.cast_nonneg _) rb _
  have d0 : 0<(d n m k:ℝ) := by exact_mod_cast dPos n m k
  have F0 : 0<F := div_pos (by norm_num) ep
  have Fk : F*k=12*H n := by dsimp only [F]; rw [←ec]; field_simp
  have logD := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) d0 dBound
  rw [Real.logb_pow] at logD
  have spend : (k:ℝ)*Real.logb 2 F≤24*H n := by
    nlinarith [mul_le_mul_of_nonneg_left (logLinear F0) kp.le]
  have log4 : Real.logb 2 (4:ℝ) = 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.logb_pow,Real.logb_self_eq_one (by norm_num)]; norm_num
  have row : Real.logb 2 ((4*(k:ℝ)*(d n m k:ℝ))^10)≤300*H n := by
    rw [Real.logb_pow,Real.logb_mul (by positivity) d0.ne',Real.logb_mul (by norm_num) kp.ne',log4]
    push_cast;linarith [logLinear kp]
  have room_ := ((Real.logb_le_iff_le_rpow (by norm_num) (show (0:ℝ)<(4*(k:ℝ)*(d n m k:ℝ))^10 by positivity)).1 row).trans (room hn huge)
  exact ⟨cap,dBound,by exact_mod_cast room_,logarithms hn huge,guessBound hn hk huge⟩

end Ssc.CoverWindow



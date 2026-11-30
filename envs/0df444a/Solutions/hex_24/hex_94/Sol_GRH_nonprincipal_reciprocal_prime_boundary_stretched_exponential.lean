-- Prove2me | solution 1 for GRH.nonprincipal_reciprocal_prime_boundary_stretched_exponential
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T04:24:49.540814+00:00
-- url     : https://prove2.me/submissions/c11656f4-3a79-4aa8-9fe3-06e9dcb8adc2

import Theorems.hex_fc.hex_94.Thm_GRH_nonprincipal_signed_prime_prefix_stretched_exponential_saving
import Theorems.hex_da.hex_66.Thm_GRH_nonprincipal_natural_prime_slope_converges_with_log_error
import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

private noncomputable def logKernel (n : ℕ) : ℝ := 1 / ((n:ℝ)*(1+Real.log n)^2)

-- The dyadic condensation argument is reused from our prime-deficit proof.
private theorem logKernel_summable : Summable logKernel := by
  apply (summable_condensed_iff_of_nonneg (fun n => by unfold logKernel;positivity) ?_).mp
  · have hs : Summable (fun n : ℕ => (((n+1:ℕ):ℝ)^2)⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
    let L := Real.log 2
    have hL : 0<L := Real.log_pos (by norm_num)
    have hL1 : L≤1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      dsimp [L];linarith
    refine Summable.of_nonneg_of_le (f:=fun n : ℕ => (L^2)⁻¹ * (((n+1:ℕ):ℝ)^2)⁻¹)
      (fun n => by unfold logKernel;positivity) ?_ (hs.mul_left _)
    intro n
    unfold logKernel
    simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_succ]
    change (2:ℝ)^n * (1 / (2^n*(1+n*L)^2)) ≤ _
    have e : (2:ℝ)^n * (1 / (2^n*(1+n*L)^2)) = ((1+n*L)^2)⁻¹ := by field_simp
    rw [e,← mul_inv,← mul_pow]
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [hL1]
  · intro m n hm hmn
    have hm1 : 1≤(m:ℝ) := by exact_mod_cast hm
    have hab : (m:ℝ)≤(n:ℝ) := by exact_mod_cast hmn
    have hp : 0<(m:ℝ) := by linarith
    have hlog := Real.log_nonneg hm1
    unfold logKernel
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul hab (pow_le_pow_left₀ (by linarith) (by linarith [Real.log_le_log hp hab]) 2)
      (sq_nonneg _) (hp.le.trans hab)

private lemma log_decay (c x : ℝ) (hc : 0<c) (hx : 1 ≤ x) :
    Real.exp (-c*Real.sqrt x)*(1+x)^3 ≤ 5760/c^6 := by
  have hs := Real.sq_sqrt (by linarith : 0≤x)
  have he := Real.pow_div_factorial_le_exp (c*Real.sqrt x) (mul_nonneg hc.le (Real.sqrt_nonneg _)) 6
  norm_num [mul_pow] at he
  have h6 : Real.sqrt x ^6 = x^3 := by rw [show (6:ℕ)=2*3 by decide,pow_mul,hs]
  rw [h6] at he
  have hp : (1+x)^3 ≤ (2*x)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  rw [neg_mul,Real.exp_neg,inv_mul_eq_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc 6)).mpr
  calc (1+x)^3*c^6 ≤ (2*x)^3*c^6 := mul_le_mul_of_nonneg_right hp (by positivity)
       _ ≤ _ := by linarith only [he]

private noncomputable abbrev mass (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), a i
private noncomputable abbrev reciprocalPrefix (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), a i/i
private noncomputable abbrev w (n : ℕ) : ℝ := 1/(n:ℝ)-1/((n:ℝ)+1)

private lemma abel (a : ℕ → ℝ) (k M : ℕ) (h : k ≤ M) :
    reciprocalPrefix a M - reciprocalPrefix a k = mass a M/(M:ℝ) - mass a k/(k:ℝ) + ∑ i ∈ Ico k M, mass a i*w i := by
  induction M,h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have A : mass a (m+1) = mass a m + a (m+1) := sum_range_succ _ _
    have S : reciprocalPrefix a (m+1) = reciprocalPrefix a m + a (m+1)/((m+1:ℕ):ℝ) := sum_range_succ _ _
    rw [A,S,sum_Ico_succ_top hm]
    dsimp only [w] at ih ⊢
    push_cast;linear_combination ih

set_option maxHeartbeats 1000000 in
theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    let f := fun n : ℕ => (if n.Prime then Real.log n else 0)*(χ (n:ZMod q)).re
    let d := (deriv χ.LFunction 1 / χ.LFunction 1).re +
      ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n)*(χ (n:ZMod q)).re/n
    ∃ a B : ℝ, 0 < a ∧ 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
      |(∑ n ∈ range (k+1), f n/n)+d| + |∑ n ∈ range (k+1), f n|/(k:ℝ) ≤
        B*Real.exp (-a*Real.sqrt (Real.log k)) := by
  let f (n : ℕ) := (if n.Prime then Real.log n else 0)*(χ (n:ZMod q)).re
  let d := (deriv χ.LFunction 1 / χ.LFunction 1).re +
    ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n)*(χ (n:ZMod q)).re/n
  obtain ⟨c,D,hc,hD,hprefix⟩ := GRH.nonprincipal_signed_prime_prefix_stretched_exponential_saving q χ hχ
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hprefix
  let a := c/2
  have ha : 0<a := by dsimp [a];linarith
  let e (n : ℕ) := Real.exp (-a*Real.sqrt (Real.log n))
  have he (n : ℕ) : 0 ≤ e n := (Real.exp_pos _).le
  let Q := 5760/a^6
  have hQ : 0 ≤ Q := by positivity
  let H := ∑' n : ℕ, logKernel n
  have hK (n : ℕ) : 0 ≤ logKernel n := by dsimp [logKernel];positivity
  have hH : 0 ≤ H := tsum_nonneg hK
  have slope_eq : reciprocalPrefix f = fun k : ℕ => ∑ p ∈ range (k+1) with p.Prime,
      Real.log p*(χ (p:ZMod q)).re/p := by
    funext k;dsimp only [reciprocalPrefix,f];rw [sum_filter]
    apply sum_congr rfl;intro n hn
    by_cases hp : n.Prime <;> simp [hp]
  have conv : Tendsto (reciprocalPrefix f) atTop (𝓝 (-d)) := by
    rw [slope_eq];exact (GRH.nonprincipal_natural_prime_slope_converges_with_log_error q χ hχ).1
  refine ⟨a,3*D+D*Q*H,ha,by positivity,?_⟩
  have log_event := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1:ℝ)
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop 1,log_event] with k hJk hk hlogk
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have h0 {n : ℕ} (hn : k ≤ n) : (0:ℝ)<n := hk'.trans_le (by exact_mod_cast hn)
  have logmon {n : ℕ} (hn : k ≤ n) : Real.log (k:ℝ) ≤ Real.log n :=
    Real.log_le_log hk' (by exact_mod_cast hn)
  have emon {n : ℕ} (hn : k ≤ n) : e n ≤ e k :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt (logmon hn)) (by linarith))
  have e1 (n : ℕ) : e n ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _))
  have rat {n : ℕ} (hn : k ≤ n) : |mass f n|/(n:ℝ) ≤ D*(e n)^2 := by
    apply (div_le_iff₀ (h0 hn)).mpr
    have E : Real.exp (-c*Real.sqrt (Real.log n)) = (e n)^2 := by
      dsimp only [e,a];rw [pow_two,←Real.exp_add];congr 1;ring
    have tmp := hJ n (hJk.trans hn);rw [E] at tmp
    change |mass f n| ≤ D*(e n)^2*n
    simpa only [mul_right_comm] using tmp
  have endpoint {n : ℕ} (hn : k ≤ n) : |mass f n/(n:ℝ)| ≤ D*e k := by
    rw [abs_div,abs_of_nonneg (h0 hn).le]
    refine (rat hn).trans (mul_le_mul_of_nonneg_left ?_ hD)
    calc (e n)^2 ≤ e n := by nlinarith only [mul_le_mul_of_nonneg_left (e1 n) (he n)]
         _ ≤ _ := emon hn
  have summand {n : ℕ} (hn : k ≤ n) : |mass f n*w n| ≤ D*Q*e k*logKernel n := by
    have hpos := h0 hn
    have logn := hlogk.trans (logmon hn)
    have Lpos : 0<1+Real.log n := by linarith
    have wnon : 0≤w n := sub_nonneg.mpr (one_div_le_one_div_of_le hpos (by linarith))
    have wdiff : w n = 1/((n:ℝ)*((n:ℝ)+1)) := by dsimp [w];field_simp <;> ring
    have fac : e n*(1+Real.log n)^2 ≤ Q := by
      refine (mul_le_mul_of_nonneg_left ?_ (he n)).trans (log_decay a (Real.log n) ha logn)
      nlinarith only [mul_nonneg (sq_nonneg (1+Real.log n)) (show 0 ≤ Real.log n by linarith)]
    have efac : (e n)^2*(1+Real.log n)^2 ≤ e k*Q := by
      calc _ = e n*(e n*(1+Real.log n)^2) := by ring
           _ ≤ _ := mul_le_mul (emon hn) fac (by positivity) (he k)
    calc |mass f n*w n| = (|mass f n|/(n:ℝ))/((n:ℝ)+1) := by
            rw [abs_mul,abs_of_nonneg wnon,wdiff,mul_one_div,div_div]
         _ ≤ (D*(e n)^2)/((n:ℝ)+1) := div_le_div_of_nonneg_right (rat hn) (by positivity)
         _ ≤ (D*(e n)^2)/(n:ℝ) := div_le_div_of_nonneg_left (by positivity) hpos (by linarith)
         _ = D*((e n)^2*(1+Real.log n)^2)*logKernel n := by
           dsimp [logKernel];field_simp <;> ring
         _ ≤ D*(e k*Q)*logKernel n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left efac hD) (hK n)
         _ = _ := by ring
  have R (M : ℕ) (hM : k ≤ M) : |reciprocalPrefix f M - reciprocalPrefix f k| ≤ (2*D+D*Q*H)*e k := by
    have terms : |∑ n ∈ Ico k M, mass f n*w n| ≤ D*Q*e k*H := by
      calc _ ≤ ∑ n ∈ Ico k M, |mass f n*w n| := abs_sum_le_sum_abs _ _
           _ ≤ ∑ n ∈ Ico k M, D*Q*e k*logKernel n :=
             sum_le_sum fun n hn => summand (mem_Ico.mp hn).1
           _ = D*Q*e k * ∑ n ∈ Ico k M, logKernel n := (mul_sum ..).symm
           _ ≤ _ := mul_le_mul_of_nonneg_left (logKernel_summable.sum_le_tsum _ (fun n _ => hK n)) (by positivity)
    rw [abel f k M hM]
    calc _ ≤ |mass f M/(M:ℝ)-mass f k/(k:ℝ)| + |∑ n ∈ Ico k M, mass f n*w n| := abs_add_le .. 
         _ ≤ _ := by linarith only [abs_sub (mass f M/(M:ℝ)) (mass f k/(k:ℝ)),endpoint hM, endpoint (le_refl k),terms]
  have lim : |-d-reciprocalPrefix f k| ≤ (2*D+D*Q*H)*e k :=
    le_of_tendsto ((conv.sub_const (reciprocalPrefix f k)).abs) (eventually_atTop.2 ⟨k,R⟩)
  have flip : |reciprocalPrefix f k+d| = |-d-reciprocalPrefix f k| := by rw [show -d-reciprocalPrefix f k=-(reciprocalPrefix f k+d) by ring,abs_neg]
  change |reciprocalPrefix f k+d| + |mass f k|/(k:ℝ) ≤ (3*D+D*Q*H)*e k
  rw [flip]
  have ep := endpoint (le_refl k)
  rw [abs_div,abs_of_nonneg hk'.le] at ep
  linarith only [lim,ep]

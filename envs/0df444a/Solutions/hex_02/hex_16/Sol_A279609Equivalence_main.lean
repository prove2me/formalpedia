-- Prove2me | solution 1 for A279609Equivalence.main
-- status  : ACCEPTED   (prove)
-- author  : @cyx
-- created : 2026-12-13T04:59:56.777088+00:00
-- url     : https://prove2.me/submissions/577fc0c3-b9a0-4c04-883c-02ee6419ba96

import Mathlib
import Theorems.hex_f4.hex_37.Thm_LeanEval_NumberTheory_lagarias_harmonic_upper_bound
import Theorems.hex_47.hex_8d.Thm_LeanEval_NumberTheory_lagarias_robin_upper_bound
import Theorems.hex_82.hex_d0.Thm_LeanEval_NumberTheory_lagarias_robin_oscillation

/-
The Riemann hypothesis and OEIS A279609. Chen Yanxi, Apache-2.0.
https://github.com/yxchen-leo/A279609-RH/tree/73d4a7aa3ce18e2d4f246a3053d3c1aeaf73880f
The statement of monotonicity follows rantech-za at Left to Solve.
The finite verification, support and growth arguments follow yxchen-leo,
https://github.com/lefttosolve2/open-math-agents/pull/227278.
The three analytic estimates are the LeanEval.NumberTheory results imported above.
-/

namespace OMA.S_oeis_a279609

/-- `m` is a colossally abundant number (A004490). -/
def IsCA (m : ℕ) : Prop :=
  1 < m ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 < k →
    (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤
      (ArithmeticFunction.sigma 1 m : ℝ) / (m : ℝ) ^ (1 + ε)

/-- `F k = floor(H(k) + exp(H(k)) * log(H(k))) - sigma(k)`, the term of A279609 at `k`. -/
noncomputable def F (k : ℕ) : ℤ :=
  ⌊((harmonic k : ℚ) : ℝ) + Real.exp ((harmonic k : ℚ) : ℝ) * Real.log ((harmonic k : ℚ) : ℝ)⌋ -
    (ArithmeticFunction.sigma 1 k : ℤ)

def Monotonicity : Prop :=
  ∀ m n : ℕ, IsCA m → IsCA n → m < n → F m ≤ F n

end OMA.S_oeis_a279609

-- Credit: @yxchen-leo
-- Robin bounds the endpoints of a power law interpolating two consecutive
-- colossally abundant numbers. Convexity extends the bound across the interval.
namespace OMA.R_oeis_a279609_R1

open Real Set OMA.S_oeis_a279609

private theorem interpolate {a b e C K s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hs : s ∈ Icc a b)
    (hl : C * exp (e*a) ≤ K * log a) (hr : C * exp (e*b) ≤ K * log b) :
    C * exp (e*s) ≤ K * log s := by
  have hExp : ConvexOn ℝ (Ioi 0) (fun x : ℝ => exp (e*x)) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x hx y hy u v hu hv huv
    have h := convexOn_exp.2 (mem_univ (e*x)) (mem_univ (e*y)) hu hv huv
    simpa only [smul_eq_mul, mul_add, mul_left_comm e] using h
  have hfun : ConvexOn ℝ (Ioi 0) (fun x : ℝ => C * exp (e*x) - K * log x) :=
    (hExp.smul hC).sub (strictConcaveOn_log_Ioi.concaveOn.smul hK)
  have hmax := hfun.le_max_of_mem_Icc ha hb hs
  exact sub_nonpos.mp (hmax.trans (max_le (sub_nonpos.mpr hl) (sub_nonpos.mpr hr)))

private theorem slope_step {a b e C K : ℝ} {g : ℝ → ℝ}
    (ha : 100 ≤ a) (hab : a ≤ b) (he : 0 < e) (hC : 0 < C) (hK : 0 < K)
    (hl : C * exp (e*a) ≤ K * log a) (hr : C * exp (e*b) ≤ K * log b)
    (hcap : ∀ s ∈ Icc a b, e * s * log s ≤ 3/2)
    (hg : Continuous g)
    (hg' : ∀ s : ℝ, 100 ≤ s → ∃ d : ℝ, HasDerivAt g d s ∧
      exp s * (K * (log s + (3/2)/s)) ≤ d) :
    g a - exp a * (C * exp (e*a)) ≤ g b - exp b * (C * exp (e*b)) := by
  let f (s : ℝ) := g s - exp s * (C * exp (e*s))
  have hcontinuous : Continuous f := by dsimp [f]; fun_prop
  have hderiv (s : ℝ) (hs : s ∈ Ioo a b) : ∃ w, HasDerivAt f w s ∧ 0 ≤ w := by
    have hs100 : 100 ≤ s := ha.trans hs.1.le
    have hspos : 0 < s := by linarith
    have hsI : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
    obtain ⟨d, hd, hdge⟩ := hg' s hs100
    have hi := interpolate (by linarith : 0<a) (by linarith : 0<b) hC.le hK.le hsI hl hr
    have hc : e * log s ≤ (3/2)/s := by
      apply (le_div_iff₀ hspos).mpr
      simpa [mul_right_comm] using hcap s hsI
    have bound : (1+e) * (C * exp (e*s)) ≤ K * (log s + (3/2)/s) := calc
      _ ≤ (1+e) * (K * log s) := mul_le_mul_of_nonneg_left hi (by linarith)
      _ = K * (log s + e * log s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (le_refl (log s)) hc) hK.le
    have hlin : HasDerivAt (fun x : ℝ => e*x) e s := by
      apply hasDerivAt_const_mul
    have hpow : HasDerivAt (fun x : ℝ => exp x * (C * exp (e*x)))
        (exp s * ((1+e) * (C * exp (e*s)))) s := by
      rw [show exp s * ((1+e) * (C * exp (e*s))) =
        exp s * (C * exp (e*s)) + exp s * (C * (exp (e*s) * e)) by ring]
      exact (Real.hasDerivAt_exp s).mul (hlin.exp.const_mul C)
    exact ⟨_, hd.sub hpow,
      sub_nonneg.mpr ((mul_le_mul_of_nonneg_left bound (exp_pos s).le).trans hdge)⟩
  have hmono : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hcontinuous.continuousOn
    · rw [interior_Icc]
      intro x hx
      obtain ⟨w, hd, _⟩ := hderiv x hx
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨w, hd, hw⟩ := hderiv x hx
      rwa [hd.deriv]
  exact hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private theorem chain {P : ℕ → Prop} {f : ℕ → ℤ}
    (h : ∀ m n : ℕ, P m → P n → m < n → (∀ k, m < k → k < n → ¬ P k) → f m ≤ f n)
    (m n : ℕ) (hm : P m) (hn : P n) (hmn : m < n) : f m ≤ f n := by
  suffices H : ∀ d a b : ℕ, b-a=d → P a → P b → a<b → f a ≤ f b from H _ m n rfl hm hn hmn
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b hd ha hb hab
    by_cases gap : ∃ k, a < k ∧ k < b ∧ P k
    · obtain ⟨k, hak, hkb, hk⟩ := gap
      exact le_trans (ih (k-a) (by omega) a k rfl ha hk hak)
        (ih (b-k) (by omega) k b rfl hk hb hkb)
    · exact h a b ha hb hab (fun k hak hkb hk => gap ⟨k,hak,hkb,hk⟩)

/-- Finite prefix. At parameter t = 65536 the last maximizer has log about
65587.809, and the next maximizer is at least twice as large. -/
def H1 : Prop :=
  ∀ m n : ℕ, IsCA m → IsCA n → m < n → log (n : ℝ) ≤ 65588 → F m ≤ F n

/-- The supporting exponent and its explicit size bound on a tail interval. -/
def H2 : Prop :=
  ∀ m n : ℕ, IsCA m → IsCA n → m < n →
    (∀ k : ℕ, m < k → k < n → ¬ IsCA k) → 65588 < log (n : ℝ) →
    5040 < m ∧ 100 ≤ log (m : ℝ) ∧
    ∃ e C : ℝ, 0 < e ∧ 0 < C ∧
      C * exp (e * log m) = (ArithmeticFunction.sigma 1 m : ℝ) / m ∧
      C * exp (e * log n) = (ArithmeticFunction.sigma 1 n : ℝ) / n ∧
      ∀ s ∈ Icc (log m) (log n), e * s * log s ≤ 3 / 2

/-- Robin's divisor inequality (its non-strict version suffices). -/
def H3 : Prop :=
  ∀ n : ℕ, 5040 < n →
    (ArithmeticFunction.sigma 1 n : ℝ) / n ≤ exp eulerMascheroniConstant * log (log n)

/-- Smooth interpolation of the harmonic expression in the coordinate s=log x.
Its derivative lower bound is an elementary real inequality. -/
def H4 : Prop :=
  ∃ g : ℝ → ℝ, Continuous g ∧
    (∀ k : ℕ, 0 < k → g (log k) =
      ((harmonic k : ℚ) : ℝ) + exp ((harmonic k : ℚ) : ℝ) * log ((harmonic k : ℚ) : ℝ)) ∧
    ∀ s : ℝ, 100 ≤ s → ∃ d : ℝ, HasDerivAt g d s ∧
      exp s * (exp eulerMascheroniConstant * (log s + (3/2)/s)) ≤ d

theorem main : H1 → H2 → H3 → H4 → OMA.S_oeis_a279609.Monotonicity := by
  intro small support robin smooth
  obtain ⟨g, hg, values, slope⟩ := smooth
  intro m n hm hn hmn
  apply chain (P := IsCA) (f := F) ?_ m n hm hn hmn
  intro a b ha hb hab hadj
  by_cases hcut : log (b : ℝ) ≤ 65588
  · exact small a b ha hb hab hcut
  obtain ⟨hm0, hstart, e, C, he, hC, hleft, hright, hcap⟩ :=
    support a b ha hb hab hadj (lt_of_not_ge hcut)
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hab' : log (a : ℝ) ≤ log (b : ℝ) := Real.log_le_log ha0 (by exact_mod_cast hab.le)
  have h := slope_step hstart hab' he hC (exp_pos eulerMascheroniConstant)
    (hleft.trans_le (robin a hm0)) (hright.trans_le (robin b (by omega))) hcap hg slope
  rw [values a (by omega), values b (by omega), exp_log ha0, exp_log hb0, hleft, hright,
    mul_div_cancel₀ _ ha0.ne', mul_div_cancel₀ _ hb0.ne'] at h
  simpa only [F, Int.floor_sub_natCast] using Int.floor_mono h

end OMA.R_oeis_a279609_R1

-- Credit: @yxchen-leo
-- The prime-layer estimate follows the approach of Caveney, Nicolas and Sondow,
-- On SA, CA, and GA numbers, Lemma 3. The cutoffs below are explicit.

namespace CA279609
open Real OMA.S_oeis_a279609
open ArithmeticFunction (sigma)

noncomputable def height (n : ℕ) : ℝ := log (sigma 1 n) - log n
noncomputable def score (e : ℝ) (n : ℕ) : ℝ := height n - e * log n

def Supports (e : ℝ) (n : ℕ) : Prop := ∀ k : ℕ, 1 < k → score e k ≤ score e n

theorem ca_iff (n : ℕ) : IsCA n ↔ 1 < n ∧ ∃ e > 0, Supports e n := by
  have hlog (e : ℝ) {k : ℕ} (hk : 1 < k) :
      log ((sigma 1 k : ℝ) / (k : ℝ) ^ (1+e)) = score e k := by
    have h : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    rw [log_div (by positivity) (by positivity), log_rpow h]
    unfold score height
    ring
  unfold IsCA Supports
  constructor <;> rintro ⟨hn, e, he, h⟩ <;> refine ⟨hn, e, he, fun k hk => ?_⟩
  · rw [← hlog e hk, ← hlog e hn]
    have hk0 : 0 < k := by omega
    exact log_le_log (by positivity) (h k hk)
  · have hk' : 0 < k := by omega
    have hn' : 0 < n := by omega
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [hlog e hk, hlog e hn]
    exact h k hk

/-- Two adjacent maximizers share the slope of their chord, including ties. -/
theorem common_support {m n : ℕ} (hm : IsCA m) (hn : IsCA n) (hmn : m < n)
    (hadj : ∀ k, m < k → k < n → ¬ IsCA k) :
    ∃ e > 0, Supports e m ∧ Supports e n ∧ score e m = score e n := by
  obtain ⟨hm1, a, ha, ham⟩ := (ca_iff _).mp hm
  obtain ⟨hn1, b, hb, hbn⟩ := (ca_iff _).mp hn
  have hmp : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog : log m < log n := log_lt_log hmp (by exact_mod_cast hmn)
  let e := (height n - height m) / (log n - log m)
  have hba : b ≤ e := (le_div_iff₀ (sub_pos.mpr hlog)).2 (by
    have h := hbn m hm1; unfold score at h; linarith)
  have hea : e ≤ a := (div_le_iff₀ (sub_pos.mpr hlog)).2 (by
    have h := ham n hn1; unfold score at h; linarith)
  have heq : score e m = score e n := by
    have he : e * (log n - log m) = height n - height m := div_mul_cancel₀ _ (sub_ne_zero.mpr hlog.ne')
    unfold score
    linarith
  have left {k : ℕ} (hk : 1 < k) (hkm : k ≤ m) : score e k ≤ score e m := by
    have h := ham k hk
    have hl := log_le_log (by exact_mod_cast (by omega : 0 < k)) (show (k : ℝ) ≤ m by exact_mod_cast hkm)
    unfold score at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hea) (sub_nonneg.mpr hl)]
  have right {k : ℕ} (hnk : n ≤ k) : score e k ≤ score e n := by
    have h := hbn k (by omega)
    have hl := log_le_log (by exact_mod_cast (by omega : 0 < n)) (show (n : ℝ) ≤ k by exact_mod_cast hnk)
    unfold score at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hl)]
  have hp : 0 < e := hb.trans_le hba
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.Icc m n) (score e)
    ⟨m, Finset.mem_Icc.mpr ⟨le_rfl, hmn.le⟩⟩
  obtain ⟨hmj, hjn⟩ := Finset.mem_Icc.mp hj
  have hjmax : Supports e j := by
    intro k hk
    by_cases hkm : k ≤ m
    · exact (left hk hkm).trans (hmax m (Finset.mem_Icc.mpr ⟨le_rfl,hmn.le⟩))
    by_cases hnk : n ≤ k
    · exact (right hnk).trans (hmax n (Finset.mem_Icc.mpr ⟨hmn.le,le_rfl⟩))
    exact hmax k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hend : score e j = score e m := by
    by_cases h : j = m
    · rw [h]
    by_cases h' : j = n
    · rw [h', heq]
    exact False.elim (hadj j (by omega) (by omega) ((ca_iff j).mpr ⟨by omega,e,hp,hjmax⟩))
  exact ⟨e,hp,fun k hk => (hjmax k hk).trans_eq hend,
    fun k hk => (hjmax k hk).trans_eq (hend.trans heq),heq⟩

end CA279609


namespace CA279609
open Real Finset
open ArithmeticFunction (sigma isMultiplicative_sigma sigma_one_apply_prime_pow)

theorem height_mul {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hc : Nat.Coprime u v) :
    height (u*v) = height u + height v := by
  unfold height
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  ring

theorem height_step {p : ℕ} (hp : p.Prime) (a : ℕ) :
    height (p^(a+1)) - height (p^a) =
      log (1 + 1/((p : ℝ)*sigma 1 (p^a))) := by
  have hrec : sigma 1 (p^(a+1)) = p*sigma 1 (p^a)+1 := by
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, geom_sum_succ]
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hS : 0 < (sigma 1 (p^a) : ℝ) := by have := hp.pos; positivity
  have hq : 1 + 1/((p : ℝ)*sigma 1 (p^a)) = (p*sigma 1 (p^a)+1)/((p : ℝ)*sigma 1 (p^a)) := by
    field_simp
  unfold height
  rw [hrec, hq, log_div (by positivity) (by positivity), log_mul hp0.ne' hS.ne']
  push_cast
  simp only [log_pow, Nat.cast_add, Nat.cast_one]
  ring

theorem height_prime {p : ℕ} (hp : p.Prime) : height p = log (1 + 1/(p:ℝ)) := by
  simpa [show height 1 = 0 by simp [height]] using height_step hp 0

theorem not_prime_of_support {e : ℝ} {n : ℕ} (he : 0 < e) (hn : 2 < n) (h : Supports e n) :
    ¬n.Prime := by
  intro hp
  have hn' : (2:ℝ) < n := by exact_mod_cast hn
  have hl := log_lt_log (by norm_num : (0:ℝ)<2) hn'
  have hi : 1/(n:ℝ) < 1/2 := one_div_lt_one_div_of_lt (by norm_num) hn'
  have hh := log_lt_log (by positivity : (0:ℝ) < 1+1/n) (show 1+1/(n:ℝ) < 1+1/2 by linarith)
  have H := h 2 (by decide)
  simp only [score,height_prime hp,height_prime Nat.prime_two,Nat.cast_ofNat] at H
  nlinarith [mul_pos he (sub_pos.mpr hl)]

/-- Removing the last copy of a prime yields e * log p * p^a ≤ 1. -/
theorem prime_weight {e : ℝ} {n p : ℕ} (hn : 2 < n) (he : 0 < e) (h : Supports e n)
    (hpn : p ∈ n.primeFactors) :
    e * ((p:ℝ) ^ (n.factorization p) * log p) ≤ 1 := by
  obtain ⟨hp,hd,hn0⟩ := Nat.mem_primeFactors.mp hpn
  have hp0 := hp.pos
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp0
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (hp.factorization_pos_of_dvd hn0 hd).ne'
  let u := ordCompl[p] n
  have hu : 0 < u := Nat.ordCompl_pos _ hn0
  have hc : Nat.Coprime p u := Nat.coprime_ordCompl hp hn0
  have hprod : p^(a+1)*u = n := by
    have H : p^(n.factorization p)*u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    rw [ha] at H
    exact H
  have hred : 1 < p^a*u := by
    by_contra! hr
    have hone : p^a*u = 1 := by have hpos := Nat.mul_pos (pow_pos hp0 a) hu; omega
    have hnp : n = p := by rw [← hprod, pow_succ', mul_assoc, hone, mul_one]
    exact not_prime_of_support he hn h (hnp ▸ hp)
  have H := h (p^a*u) hred
  rw [← hprod] at H
  simp only [score, height_mul (pow_pos hp0 _) hu (hc.pow_left _), Nat.cast_mul, Nat.cast_pow,
    log_mul (pow_ne_zero a hpR.ne') (show (u:ℝ) ≠ 0 by exact_mod_cast hu.ne'),
    log_mul (pow_ne_zero (a+1) hpR.ne') (show (u:ℝ) ≠ 0 by exact_mod_cast hu.ne'),
    log_pow, Nat.cast_add_one] at H
  have hg := height_step hp a
  have hS : 0 < (sigma 1 (p^a) : ℝ) := by positivity
  have hlog := log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+1/(p*sigma 1 (p^a):ℝ))
  have hpow : p^a ≤ sigma 1 (p^a) := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ]; omega
  have hlarge : (p:ℝ)^(a+1) ≤ p*sigma 1 (p^a) := by
    rw [pow_succ']; gcongr; exact_mod_cast hpow
  have hstep : e * log p ≤ 1/(p:ℝ)^(a+1) := by
    apply le_trans _ (one_div_le_one_div_of_le (pow_pos hpR _) hlarge)
    linarith
  rw [ha]
  have he' := (le_div_iff₀ (pow_pos hpR (a+1))).mp hstep
  change e*((p:ℝ)^(a+1)*log p) ≤ 1
  simpa only [mul_assoc,mul_comm,mul_left_comm] using he'

theorem missing_prime {e : ℝ} {m p : ℕ} (hm : 1 < m) (h : Supports e m)
    (hp : p.Prime) (hmiss : ¬p ∣ m) : 1 / ((p:ℝ)+1) ≤ e * log p := by
  have hm0 : 0 < m := by omega
  have hp0 := hp.pos
  have hpm : 1 < p*m := by nlinarith [hp.one_lt, Nat.mul_le_mul_right m hp.one_le]
  have hm' := h (p*m) hpm
  rw [score, score, height_mul hp0 hm0 (hp.coprime_iff_not_dvd.mpr hmiss),height_prime hp,
    Nat.cast_mul, log_mul (by positivity) (by positivity)] at hm'
  have hlog := one_sub_inv_le_log_of_pos (by positivity : (0:ℝ) < 1+1/(p:ℝ))
  have heq : 1 - (1+1/(p:ℝ))⁻¹ = 1/((p:ℝ)+1) := by field_simp; ring
  linarith

end CA279609


namespace CA279609
open Real Finset

/-- The numerical bounds on log L used in the uniform estimate. -/
theorem tail_logs {L : ℝ} (hL : 65536 ≤ L) :
    256 ≤ √L ∧ 10 < log L ∧ log L ≤ 3/64 * √L := by
  have h0 : 0 ≤ L := by linarith
  have hY := Real.sq_sqrt h0
  have h256 : 256 ≤ √L := (Real.le_sqrt (by norm_num) h0).2 (by norm_num; linarith)
  have hc : log 256 = 8 * log 2 := by rw [show (256:ℝ) = 2^8 by norm_num, log_pow]; norm_num
  have hl := log_le_log (by norm_num : (0:ℝ)<256) h256
  have hs : log L = 2 * log (√L) := by conv_lhs => rw [← hY, log_pow]; norm_num
  have hr := log_le_sub_one_of_pos (show 0 < √L / 256 by linarith)
  rw [log_div (by linarith) (by norm_num), hc] at hr
  rw [hc] at hl
  exact ⟨h256, by linarith [log_two_gt_d9], by linarith [log_two_lt_d9]⟩

/-- Under the contrary slope assumption, group the multiplicities into the
first prime layer, second prime layer and all remaining copies of small primes. -/
theorem prime_cutoffs {L P : ℝ} {a : ℕ} (hL : 65536 ≤ L) (hP : 2 ≤ P)
    (ha : 1 ≤ a) (hweight : P^a * log P ≤ (2/3) * L * log L) :
    P ≤ 7/10 * L ∧ (2 ≤ a → P ≤ 6/5 * √L) ∧ (3 ≤ a → P ≤ √L/5) ∧
      a * log P ≤ 2 * log L := by
  obtain ⟨hY, hlog, hu⟩ := tail_logs hL
  have hP0 : 0 < P := by linarith
  have hL0 : 0 < L := by linarith
  have hSq := Real.sq_sqrt hL0.le
  have hlogP : 1/2 ≤ log P := by linarith [log_le_log (by norm_num : (0:ℝ)<2) hP, log_two_gt_d9]
  have hw {j : ℕ} (hj : j ≤ a) : P^j * log P ≤ (2/3) * L * log L :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hj) (by linarith)).trans hweight
  constructor
  · by_contra! h
    have h1 := hw ha
    rw [pow_one] at h1
    have hr := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 7/10)
    norm_num at hr
    have hl := log_le_log (by positivity : 0 < 7/10*L) h.le
    rw [log_mul (by norm_num) hL0.ne'] at hl
    have hm := mul_le_mul h.le (show log L - 3/7 ≤ log P by linarith) (by linarith)
      (show 0 ≤ P by linarith)
    nlinarith [mul_pos hL0 (show 0 < log L - 9 by linarith)]
  constructor
  · intro ha2
    by_contra! h
    have hs : (4/3)*L < P^2 := by
      have h2 := mul_self_lt_mul_self (by positivity : 0 ≤ 6/5*√L) h
      nlinarith
    have hl := log_le_log hL0 (show L ≤ P^2 by linarith)
    rw [log_pow] at hl
    norm_num at hl
    have hm := mul_lt_mul_of_pos_right hs (show 0 < log P by linarith)
    nlinarith [hw ha2, mul_nonneg hL0.le (sub_nonneg.mpr hl)]
  constructor
  · intro ha3
    by_contra! h
    have hgt : (√L/5)^3 < P^3 := pow_lt_pow_left₀ h (by positivity) (by decide)
    have hs : 2*L < P^3 := by
      have hc := mul_nonneg (show 0 ≤ √L-250 by linarith) (sq_nonneg (√L))
      nlinarith
    have hl := log_le_log hL0 (show L ≤ P^3 by linarith)
    rw [log_pow] at hl
    norm_num at hl
    nlinarith [hw ha3, mul_lt_mul_of_pos_right hs (show 0 < log P by linarith),
      mul_nonneg hL0.le (sub_nonneg.mpr hl)]
  · have hyL : √L ≤ L := by nlinarith [mul_nonneg (show 0 ≤ √L-1 by linarith) (Real.sqrt_nonneg L)]
    have hl : log L ≤ L/2 := by linarith
    have hpow : P^a ≤ L^2 := by
      nlinarith [mul_nonneg (pow_nonneg hP0.le a) (sub_nonneg.mpr hlogP),
        mul_nonneg hL0.le (sub_nonneg.mpr hl)]
    have h := log_le_log (pow_pos hP0 a) hpow
    simpa [log_pow] using h

end CA279609

namespace CA279609
open Real Finset

private theorem prime_log_sum_le {S : Finset ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ p ∈ S, p.Prime ∧ (p:ℝ) ≤ x) :
    ∑ p ∈ S, log (p:ℝ) ≤ log 4 * x := by
  apply le_trans _ (Chebyshev.theta_le_log4_mul_x hx)
  rw [Chebyshev.theta_eq_sum_primesLE]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (h p hp).2,(h p hp).1⟩
  · intro p hp _
    exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)

/-- Summing the three layer bounds contradicts the identity log n = L. -/
theorem large_prime_power {n : ℕ} (hL : 65536 ≤ log n) :
    ∃ p ∈ n.primeFactors, (2/3)*log n*log (log n) <
      (p:ℝ)^(n.factorization p) * log p := by
  by_contra! h
  let L := log n
  let Y := √L
  let S := n.primeFactors
  let T := S.filter (fun p => 2 ≤ n.factorization p)
  let U := S.filter (fun p => 3 ≤ n.factorization p)
  obtain ⟨hY, hlo, hhi⟩ := tail_logs hL
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hSq : Y^2 = L := Real.sq_sqrt hL0.le
  have cut (p : ℕ) (hp : p ∈ S) := prime_cutoffs hL
    (show 2 ≤ (p:ℝ) by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
    (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
      (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)) (h p hp)
  have hS : ∑ p ∈ S, log (p:ℝ) ≤ log 4 * (7/10 * L) :=
    prime_log_sum_le (by positivity) fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, (cut p hp).1⟩
  have hT : ∑ p ∈ T, log (p:ℝ) ≤ log 4 * (6/5 * Y) := by
    apply prime_log_sum_le (by positivity)
    intro p hp
    obtain ⟨hmem,ha⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hmem, (cut p hmem).2.1 ha⟩
  have hU : (U.card : ℝ) ≤ Y/5 := by
    have hsub : U ⊆ Finset.Icc 1 ⌊Y/5⌋₊ := by
      intro p hp
      obtain ⟨hmem,ha⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hmem).one_le,
        Nat.le_floor ((cut p hmem).2.2.1 ha)⟩
    have hc : U.card ≤ ⌊Y/5⌋₊ := by simpa using Finset.card_le_card hsub
    exact (show (U.card:ℝ) ≤ (⌊Y/5⌋₊:ℕ) by exact_mod_cast hc).trans (Nat.floor_le (by positivity))
  have hdecomp : L ≤ (∑ p ∈ S, log (p:ℝ)) + (∑ p ∈ T, log (p:ℝ)) + U.card * (2*log L) := by
    have he : L = ∑ p ∈ S, (n.factorization p : ℝ) * log p := log_nat_eq_sum_factorization n
    nth_rw 1 [he]
    rw [← nsmul_eq_mul, ← sum_const]
    unfold T U
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hp0 : 0 ≤ log p := log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    by_cases h3 : 3 ≤ n.factorization p
    · simp only [if_pos h3, if_pos (show 2 ≤ n.factorization p by omega)]
      linarith [(cut p hp).2.2.2]
    · have ha : 0 < n.factorization p := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
          (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
      have : n.factorization p = 1 ∨ n.factorization p = 2 := by omega
      rcases this with h1 | h2
      · simp [h1]
      · simp [h2, two_mul]
  have h4 : log 4 ≤ 139/100 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; linarith [log_two_lt_d9]
  have hY' : 256 ≤ Y := hY
  have hYL : 256*Y ≤ L := by nlinarith [mul_nonneg hY0 (sub_nonneg.mpr hY')]
  have hlog : log L ≤ 3/64*Y := hhi
  have hlog0 : 0 ≤ log L := by change 0 ≤ log (log n); linarith
  have hU' := mul_le_mul hU (show 2*log L ≤ 2*(3/64*Y) by linarith) (by positivity)
    (show 0 ≤ Y/5 by positivity)
  have hS' := hS.trans (mul_le_mul_of_nonneg_right h4 (show 0 ≤ 7/10*L by positivity))
  have hT' := hT.trans (mul_le_mul_of_nonneg_right h4 (show 0 ≤ 6/5*Y by positivity))
  nlinarith only [hdecomp,hSq,hYL,hS',hT',hU',hL0]

end CA279609


namespace CA279609
open Real Set Finset OMA.S_oeis_a279609
open ArithmeticFunction (sigma)

/-- The same bound applies to every supporting exponent at the upper endpoint. -/
theorem exponent_cap {e : ℝ} {n : ℕ} (hn : 2 < n) (he : 0 < e) (H : Supports e n)
    (hL : 65536 ≤ log n) : e * log n * log (log n) ≤ 3/2 := by
  obtain ⟨p,hp,hw⟩ := large_prime_power hL
  have h := mul_lt_mul_of_pos_left hw he
  have hp' := prime_weight hn he H hp
  linarith

theorem theta_1024 : 100 ≤ Chebyshev.theta 1024 := by
  have h := Chebyshev.theta_ge 1024
  norm_num at h
  have h10 : log 1024 = 10 * log 2 := by rw [show (1024:ℝ)=2^10 by norm_num,log_pow]; norm_num
  have h11 : log 1025 ≤ 11 * log 2 := by
    calc
      _ ≤ log ((2:ℝ)^11) := log_le_log (by norm_num) (by norm_num)
      _ = _ := by rw [log_pow]; norm_num
  linarith [log_two_gt_d9,log_two_lt_d9]

/-- Every prime up to 1024 divides any maximizer with this small an exponent. -/
theorem lower_endpoint {e : ℝ} {m : ℕ} {L : ℝ} (hm : 1 < m) (he : 0 < e)
    (H : Supports e m) (hL : 65536 ≤ L) (hcap : e*L*log L ≤ 3/2) :
    5040 < m ∧ 100 ≤ log m := by
  have hL0 : 0 < L := by linarith
  have hsmall : e*log L < 1/1025 := by
    have h1 : e*log L ≤ (3/2)/L := (le_div_iff₀ hL0).mpr (by linarith)
    apply lt_of_le_of_lt h1
    apply (div_lt_iff₀ hL0).2
    linarith
  have hsub : Nat.primesLE 1024 ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hp1,hprime⟩ := Nat.mem_primesLE.mp hp
    apply hprime.mem_primeFactors _ (by omega)
    by_contra hd
    have hpR : (p:ℝ) ≤ 1024 := by exact_mod_cast hp1
    have hlog := log_le_log (show (0:ℝ)<p by exact_mod_cast hprime.pos) (show (p:ℝ) ≤ L by linarith)
    have hlow : 1/(1025:ℝ) ≤ 1/((p:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [missing_prime hm H hprime hd, mul_le_mul_of_nonneg_left hlog he.le]
  have hdvd : primorial 1024 ∣ m :=
    (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd m)
  have ht : Chebyshev.theta 1024 ≤ log m := by
    rw [Chebyshev.theta_eq_log_primorial]
    norm_num only [Nat.floor_ofNat]
    apply log_le_log (by exact_mod_cast primorial_pos 1024)
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < m) hdvd
  have hl := theta_1024.trans ht
  refine ⟨?_,hl⟩
  by_contra! h
  have h2 := log_le_log (show (0:ℝ) < m by exact_mod_cast (by omega : 0 < m))
    (show (m:ℝ) ≤ (2:ℝ)^13 by norm_num; exact_mod_cast (by omega : m ≤ 8192))
  rw [log_pow] at h2
  norm_num at h2
  linarith [log_two_lt_d9]

/-- The analytic threshold is 65536, slightly below the end of the first certificate. -/
theorem support_at_height {m n : ℕ} (hm : IsCA m) (hn : IsCA n) (hmn : m < n)
    (hadj : ∀ k : ℕ, m < k → k < n → ¬ IsCA k) (hcut : 65536 ≤ log n) :
    5040 < m ∧ 100 ≤ log m ∧
    ∃ e C : ℝ, 0 < e ∧ 0 < C ∧
      C * exp (e * log m) = (sigma 1 m : ℝ) / m ∧
      C * exp (e * log n) = (sigma 1 n : ℝ) / n ∧
      ∀ s ∈ Icc (log m) (log n), e * s * log s ≤ 3 / 2 := by
  obtain ⟨e,he,hm',hn',heq⟩ := common_support hm hn hmn hadj
  have hn2 : 2 < n := by
    have h := log_le_sub_one_of_pos (show (0:ℝ)<n by exact_mod_cast (by have := hn.1; omega : 0<n))
    by_contra! hle
    linarith [show (n:ℝ) ≤ 2 by exact_mod_cast hle]
  have hc := exponent_cap hn2 he hn' hcut
  obtain ⟨h5040,h100⟩ := lower_endpoint hm.1 he hm' hcut hc
  have H {k : ℕ} (hk : 0 < k) :
      exp (score e k) * exp (e*log k) = (sigma 1 k : ℝ) / k := by
    rw [← exp_add]; simp [score,height,exp_sub,exp_log,show (0:ℝ)<k by exact_mod_cast hk,
      show 0 < (sigma 1 k : ℝ) by positivity]
  refine ⟨h5040,h100,e,exp (score e m),he,exp_pos _,H (by omega),heq ▸ H (by omega),?_⟩
  intro s hs
  have hs1 : 1 ≤ s := by linarith [hs.1]
  have hnpos : 0 ≤ e * log n := by have := hs.2; nlinarith [mul_nonneg he.le (by linarith : 0 ≤ log n)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hs.2 he.le)
    (log_le_log (by linarith) hs.2) (log_nonneg hs1) hnpos).trans hc

theorem h2 : OMA.R_oeis_a279609_R1.H2 := by
  intro m n hm hn hmn hadj hcut
  exact support_at_height hm hn hmn hadj (by linarith)
end CA279609

theorem CA279609.supportBound : OMA.R_oeis_a279609_R1.H2 := CA279609.h2

namespace A279609
open Real

/-- Uniform slack in the logarithmic part of the H4 derivative estimate. -/
theorem log_margin {s c : ℝ} (hs : 100 ≤ s) (hc : 54 / 100 ≤ c) (hc' : c ≤ 1) :
    log s + (38 / 25) / s ≤ log (s + c) + 1 / (s + c) := by
  have h : 0 < s := by linarith
  have ht : 0 < s + c := by linarith
  have hl := one_sub_inv_le_log_of_pos (div_pos ht h)
  rw [log_div ht.ne' h.ne', inv_div] at hl
  have hr : (38 / 25) / s ≤ (1 + c) / (s + c) := by
    apply (div_le_div_iff₀ h ht).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) h.le]
  have he : (1 + c) / (s + c) = 1 - s / (s + c) + 1 / (s + c) := by
    field_simp
    ring
  linarith [he]

end A279609
namespace A279609
open Real Set
noncomputable def harmonicTerm (n : ℕ) (x : ℝ) : ℝ :=
  1 / (n + 1 : ℝ) - 1 / (n + 1 + x : ℝ)

noncomputable def harmonicExtension (x : ℝ) := ∑' n, harmonicTerm n x

private lemma majorant : Summable (fun n : ℕ => 1 / (n + 1 : ℝ)^2) := by
  simpa [Function.comp_def] using ((summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
    (Nat.succ_injective))

theorem extension_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt harmonicExtension (∑' n : ℕ, 1 / (n + 1 + x : ℝ)^2) x := by
  apply hasDerivAt_tsum_of_isPreconnected (g := harmonicTerm)
    (g' := fun n y => 1 / (n + 1 + y : ℝ)^2) majorant
    isOpen_Ioi (convex_Ioi (0 : ℝ)).isPreconnected (y₀ := 1)
  · intro n y hy
    have ha : 0 < (n + 1 + y : ℝ) := by have : 0 < y := hy; positivity
    have hd := ((hasDerivAt_id y).const_add (n + 1 : ℝ)).inv ha.ne'
    unfold harmonicTerm
    simpa [one_div, div_eq_mul_inv] using hd.const_sub (1 / (n + 1 : ℝ))
  · intro n y hy
    have : 0 < y := hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) this.le])
  · norm_num
  · apply Summable.of_nonneg_of_le _ _ majorant
    · intro n
      unfold harmonicTerm
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
    · intro n
      unfold harmonicTerm
      have ha : 0 < (n + 1 : ℝ) := by positivity
      have hb : 0 < (n + 1 + 1 : ℝ) := by positivity
      field_simp
      nlinarith
  · exact hx
end A279609

namespace A279609
open Real Filter Finset
open scoped Topology
private theorem reciprocal_diff {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℕ => 1 / (n + a : ℝ) - 1 / ((n+1 : ℕ) + a : ℝ)) (1/a) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg ?_ _).2 ?_
  · intro n
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  · simp only [Finset.sum_range_sub', Nat.cast_zero, zero_add]
    have h : Tendsto (fun n : ℕ => (n : ℝ) + a) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using (tendsto_const_nhds (x := 1/a)).sub (tendsto_inv_atTop_zero.comp h)

theorem extension_harmonic (k : ℕ) :
    HasSum (fun n => harmonicTerm n k) ((harmonic k : ℚ) : ℝ) := by
  induction k with
  | zero => simp [harmonicTerm]
  | succ k ih =>
    have hd := reciprocal_diff (a := 1 + (k : ℝ)) (by positivity)
    convert ih.add hd using 1
    · ext n
      unfold harmonicTerm
      push_cast
      try simp only [Pi.add_apply]
      ring_nf
    · rw [harmonic_succ]
      push_cast
      ring

theorem extension_slope_bounds {x : ℝ} (hx : 0 < x) :
    1/(x+1) ≤ (∑' n : ℕ, 1 / (n + 1 + x : ℝ)^2) ∧
    (∑' n : ℕ, 1 / (n + 1 + x : ℝ)^2) ≤ 1/x := by
  have hsum : Summable (fun n : ℕ => 1 / (n + 1 + x : ℝ)^2) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ majorant
    intro n
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hx.le]
  constructor
  · rw [← (reciprocal_diff (a := x+1) (by positivity)).tsum_eq]
    apply Summable.tsum_le_tsum _ (reciprocal_diff (a := x+1) (by positivity)).summable hsum
    intro n
    push_cast
    have ht : 0 < (n + 1 + x : ℝ) := by positivity
    have hu : 0 < (n + (x+1) : ℝ) := by positivity
    have hv : 0 < (n + 1 + (x+1) : ℝ) := by positivity
    field_simp
    nlinarith [sq_nonneg (n + 1 + x : ℝ)]
  · rw [← (reciprocal_diff hx).tsum_eq]
    apply Summable.tsum_le_tsum _ hsum (reciprocal_diff hx).summable
    intro n
    push_cast
    have ht : 0 < (n + x : ℝ) := by positivity
    have hu : 0 < (n + 1 + x : ℝ) := by positivity
    field_simp
    nlinarith
end A279609


namespace A279609
open Real Set

private theorem gamma_lower : 54 / 100 ≤ eulerMascheroniConstant := by
  apply le_trans _ (eulerMascheroniSeq_lt_eulerMascheroniConstant 16).le
  have hl : log 17 ≤ 284 / 100 := by
    apply (log_le_iff_le_exp (by norm_num)).2
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  unfold eulerMascheroniSeq
  norm_num at *
  linarith

private theorem harmonic_lower {x : ℝ} (hx : 0 < x) :
    log x + eulerMascheroniConstant ≤ harmonicExtension x := by
  let f (t : ℝ) := harmonicExtension t - log t
  have hd {t : ℝ} (ht : 0 < t) := (extension_hasDerivAt ht).sub (hasDerivAt_log ht.ne')
  have hm : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · intro t ht
      exact (hd ht).continuousAt.continuousWithinAt
    · rw [isOpen_Ioi.interior_eq]
      intro t ht
      exact (hd ht).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioi.interior_eq]
      intro t ht
      change deriv (harmonicExtension - log) t ≤ 0
      rw [(hd ht).deriv]
      simpa [one_div] using sub_nonpos.mpr (extension_slope_bounds ht).2
  obtain ⟨n, hn⟩ := exists_nat_gt x
  have hn' : 0 < (n : ℝ) := hx.trans hn
  have hh := hm hx hn' hn.le
  have hg := (eulerMascheroniConstant_lt_eulerMascheroniSeq' n).le
  simp [eulerMascheroniSeq', show n ≠ 0 by exact_mod_cast hn'.ne'] at hg
  change harmonicExtension n - log n ≤ harmonicExtension x - log x at hh
  rw [show harmonicExtension n = _ from (extension_harmonic n).tsum_eq] at hh
  linarith

private theorem log_inv_mono {v u : ℝ} (hv : 1 ≤ v) (hu : v ≤ u) :
    log v + 1/v ≤ log u + 1/u := by
  have vp : 0 < v := by linarith
  have up : 0 < u := vp.trans_le hu
  have h := one_sub_inv_le_log_of_pos (div_pos up vp)
  rw [log_div up.ne' vp.ne', inv_div] at h
  have hr : 1/v - 1/u ≤ 1 - v/u := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hu)]
  linarith

private theorem exp_slack {s : ℝ} (hs : 100 ≤ s) :
    log s + (151/100)/s ≤ exp s * ((1/100)/s) := by
  have hp : 0 < s := by linarith
  have he := sum_le_exp_of_nonneg hp.le 5
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at he
  have h2 : 10000 ≤ s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ s+100)]
  have he' : 100*s^2 ≤ exp s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg s), pow_nonneg hp.le 3]
  have hl := log_le_sub_one_of_pos hp
  have hr : (151/100)/s ≤ 1 := (div_le_one hp).2 (by linarith)
  calc
    _ ≤ s := by linarith
    _ ≤ _ := by field_simp; nlinarith
end A279609

namespace A279609
open Real Set Filter
open scoped Topology

noncomputable def profile (s : ℝ) := harmonicExtension (exp s)
noncomputable def envelope (s : ℝ) := profile s + exp (profile s) * log (profile s)
noncomputable def witness (s : ℝ) := envelope (max s 0)

private theorem profile_lower (s : ℝ) : s + eulerMascheroniConstant ≤ profile s := by
  simpa [profile] using harmonic_lower (exp_pos s)

theorem witness_continuous : Continuous witness := by
  apply continuous_iff_continuousAt.2
  intro s
  have hp : ContinuousAt profile (max s 0) :=
    (extension_hasDerivAt (exp_pos _)).continuousAt.comp continuous_exp.continuousAt
  have hpos : 0 < profile (max s 0) := by
    linarith [profile_lower (max s 0), le_max_right s 0, gamma_lower]
  change ContinuousAt (envelope ∘ (fun t : ℝ => max t 0)) s
  apply ContinuousAt.comp (f := fun t : ℝ => max t 0) (g := envelope)
  · exact (hp.add ((Real.continuous_exp.continuousAt.comp hp).mul (hp.log hpos.ne')))
  · exact (continuous_id.continuousAt.max continuous_const.continuousAt)

theorem witness_interp (k : ℕ) (hk : 0 < k) :
    witness (log k) = (harmonic k : ℝ) + exp (harmonic k : ℝ) * log (harmonic k : ℝ) := by
  have h : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  simp [witness,envelope,profile,max_eq_left (log_nonneg h),exp_log (by positivity : 0 < (k : ℝ)),
    harmonicExtension,(extension_harmonic k).tsum_eq]

/-- The strict derivative estimate in log coordinates, retaining the margin for (12). -/
theorem witness_slope_strict {s : ℝ} (hs : 100 ≤ s) :
    ∃ d, HasDerivAt witness d s ∧
      exp s * (exp eulerMascheroniConstant * (log s + (151/100)/s)) < d := by
  let x := exp s
  let u := profile s
  let v := s + eulerMascheroniConstant
  let D := ∑' n : ℕ, 1 / (n + 1 + x : ℝ)^2
  have hx : 0 < x := exp_pos _
  have hv : 1 ≤ v := by dsimp [v]; linarith [gamma_lower]
  have hu : v ≤ u := profile_lower _
  have up : 0 < u := by linarith
  have hd : HasDerivAt profile (D*x) s :=
    (extension_hasDerivAt hx).comp s (hasDerivAt_exp s)
  have he : HasDerivAt envelope (D*x*(1 + exp u * (log u + 1/u))) s := by
    convert hd.add (hd.exp.mul (hd.log up.ne')) using 1 <;> try rfl
    ring
  refine ⟨_, he.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [lt_mem_nhds (by linarith : 0 < s)] with y hy
    simp [witness, max_eq_left hy.le]
  have hh : 1/(x+1) ≤ D := (extension_slope_bounds hx).1
  have hc := log_margin hs gamma_lower (eulerMascheroniConstant_lt_two_thirds.le.trans (by norm_num))
  have hl := log_inv_mono hv hu
  have hlog : 0 ≤ log u + 1/u := add_nonneg (log_nonneg (hv.trans hu)) (by positivity)
  have hm : log s + (38/25)/s ≤ log u + 1/u := hc.trans hl
  have hg : x * exp eulerMascheroniConstant ≤ exp u := by
    rw [← exp_add]; exact exp_le_exp.mpr hu
  let A := log s + (151/100)/s
  have hmul : exp u * (log u + 1/u) ≥ (x * exp eulerMascheroniConstant) * (log s + (38/25)/s) :=
    mul_le_mul hg hm (by positivity [log_nonneg (by linarith : 1 ≤ s)]) (exp_pos _).le
  have hmain : (x+1)*A ≤ x*(log s + (38/25)/s) := by
    have ht : log s + (38/25)/s = A + (1/100)/s := by dsimp [A]; ring
    rw [ht]; nlinarith [exp_slack hs, show exp s = x from rfl]
  have hx' : 0 < x+1 := by positivity
  calc
    _ = x * (exp eulerMascheroniConstant * A) := rfl
    _ ≤ (1/(x+1)*x) * ((x*exp eulerMascheroniConstant)*(log s + (38/25)/s)) := by
      let B := log s + (38/25)/s
      change x * (_ * A) ≤ (1/(x+1)*x) * ((x*_) * B)
      calc
        _ = (x * exp eulerMascheroniConstant / (x+1)) * ((x+1)*A) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hmain (by positivity)
        _ = _ := by dsimp only [B]; ring
    _ < _ := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (mul_le_mul_of_nonneg_right hh hx.le) (by linarith only [hmul])
      (by positivity [log_nonneg (by linarith : 1 ≤ s)])
      (mul_pos (lt_of_lt_of_le (by positivity : 0 < 1/(x+1)) hh) hx)

theorem witness_slope {s : ℝ} (hs : 100 ≤ s) :
    ∃ d, HasDerivAt witness d s ∧ exp s * (exp eulerMascheroniConstant * (log s + (3/2)/s)) ≤ d := by
  obtain ⟨d, hd, h⟩ := witness_slope_strict hs
  refine ⟨d, hd, le_trans ?_ h.le⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (by linarith)))
    (exp_pos _).le) (exp_pos _).le
end A279609


theorem A279609.smoothBound : OMA.R_oeis_a279609_R1.H4 :=
  ⟨A279609.witness, A279609.witness_continuous, A279609.witness_interp,
    fun _ hs => A279609.witness_slope hs⟩

namespace A279609Certificate
open Real Finset CA279609 OMA.S_oeis_a279609
open ArithmeticFunction (sigma sigma_one_apply_prime_pow)

/-- The parameter where the exponent of p changes from a to a+1. -/
noncomputable def rate (p a : ℕ) : ℝ :=
  (height (p ^ (a+1)) - height (p^a)) / log p

theorem rate_formula {p : ℕ} (hp : p.Prime) (a : ℕ) :
    rate p a = log (1 + 1 / ((p : ℝ) * sigma 1 (p^a))) / log p := by
  rw [rate, height_step hp a]

theorem rate_antitone {p : ℕ} (hp : p.Prime) : Antitone (rate p) := by
  intro a b hab
  have hp0 := hp.pos
  have hdiv : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hS : sigma 1 (p^a) ≤ sigma 1 (p^b) := by
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
    apply sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (Nat.add_le_add_right hab 1))
    intros; positivity
  rw [rate_formula hp, rate_formula hp]
  apply div_le_div_of_nonneg_right _ hdiv.le
  apply log_le_log (by positivity)
  apply add_le_add_right
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS) (by positivity)

/-- Comparing adjoining prime powers cancels their common coprime factor. -/
theorem score_step {p u : ℕ} (hp : p.Prime) (hu : 0 < u) (hc : Nat.Coprime p u)
    (e : ℝ) (a : ℕ) :
    score e (p^(a+1)*u) - score e (p^a*u) = (rate p a - e) * log p := by
  have hp0 := hp.pos
  have hlog : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hup : (u:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have hpp : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [score, height_mul (pow_pos hp0 _) hu (hc.pow_left _), Nat.cast_mul, Nat.cast_pow,
    log_mul (pow_ne_zero a hpp) hup, log_mul (pow_ne_zero (a+1) hpp) hup,
    log_pow, Nat.cast_add_one,rate,sub_mul,div_mul_cancel₀ _ hlog.ne']
  ring

theorem next_rate_le {n p : ℕ} {e : ℝ} (hn : 1 < n) (hs : Supports e n) (hp : p.Prime) :
    rate p (n.factorization p) ≤ e := by
  let a := n.factorization p
  let u := ordCompl[p] n
  have hn0 : n ≠ 0 := by omega
  have hu : 0 < u := Nat.ordCompl_pos p hn0
  have hc : Nat.Coprime p u := Nat.coprime_ordCompl hp hn0
  have hval : p^a*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hval' : p^(a+1)*u = p*n := by rw [pow_succ',mul_assoc,hval]
  have hpn : 1 < p*n := lt_of_lt_of_le hn (Nat.le_mul_of_pos_left _ hp.pos)
  have h := hs (p^(a+1)*u) (hval' ▸ hpn)
  rw [← hval] at h
  have hd := score_step hp hu hc e a
  have hlog : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  change rate p a ≤ e
  by_contra! hh
  linarith [mul_pos (sub_pos.mpr hh) hlog]

theorem occupied_rate_ge {n p j : ℕ} {e : ℝ} (hn : 2 < n) (he : 0 < e) (hs : Supports e n)
    (hp : p.Prime) (hj : j < n.factorization p) : e ≤ rate p j := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n.factorization p ≠ 0)
  let u := ordCompl[p] n
  have hn0 : n ≠ 0 := by omega
  have hu : 0 < u := Nat.ordCompl_pos p hn0
  have hc : Nat.Coprime p u := Nat.coprime_ordCompl hp hn0
  have hval : p^(a+1)*u=n := by
    have h : p^(n.factorization p)*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
    simpa only [ha] using h
  have hred : 1 < p^a*u := by
    by_contra! h
    have h1 : p^a*u=1 := by have hpos := Nat.mul_pos (pow_pos hp.pos a) hu; omega
    have hnp : n=p := by rw [←hval,pow_succ',mul_assoc,h1,mul_one]
    exact not_prime_of_support he hn hs (hnp ▸ hp)
  have h := hs (p^a*u) hred
  rw [← hval] at h
  have hd := score_step hp hu hc e a
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  apply le_trans _ (rate_antitone hp (by omega : j ≤ a))
  by_contra! hh
  linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hh) hl]

/-- The strict maximum among the next marginal rates at a finite state. -/
def Best (u p : ℕ) : Prop :=
  p.Prime ∧ ∀ q : ℕ, q.Prime → q ≠ p → rate q (u.factorization q) < rate p (u.factorization p)

/-- If u is a proper divisor of a CA number, the next uniquely selected
prime must still be available in that number. -/
theorem force_next {n u p : ℕ} (hn : 2 < n) (hc : IsCA n) (hu : 0 < u)
    (hd : u ∣ n) (hlt : u < n) (hb : Best u p) : u*p ∣ n := by
  obtain ⟨hn1,e,he,hs⟩ := (ca_iff n).mp hc
  have hn0 : n ≠ 0 := by omega
  have hle := (Nat.factorization_le_iff_dvd hu.ne' hn0).mpr hd
  have hex : ∃ q, u.factorization q < n.factorization q := by
    by_contra! h
    exact hlt.not_ge (Nat.le_of_dvd hu ((Nat.factorization_le_iff_dvd hn0 hu.ne').mp h))
  obtain ⟨q,hq⟩ := hex
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors
    (show q ∈ n.factorization.support from Finsupp.mem_support_iff.mpr (by omega))
  have hP : u.factorization p < n.factorization p := by
    by_contra! h
    have heq := le_antisymm (hle p) h
    have hpq : q ≠ p := by rintro rfl; omega
    have h1 := occupied_rate_ge hn he hs hqp hq
    have h2 := next_rate_le hn1 hs hb.1
    rw [←heq] at h2
    linarith [hb.2 q hqp hpq]
  apply (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hu.ne' hb.1.ne_zero) hn0).mp
  intro r
  rw [Nat.factorization_mul hu.ne' hb.1.ne_zero, Finsupp.add_apply, hb.1.factorization]
  by_cases hr : p = r
  · subst r; simp; omega
  · simpa [Finsupp.single_apply,hr] using hle r

theorem best_one : Best 1 2 := by
  refine ⟨Nat.prime_two, fun q hq hne => ?_⟩
  have hq2 : (2:ℝ) < q := by exact_mod_cast (by have := hq.two_le; omega : 2 < q)
  have hq0 := hq.pos
  have hqR : 0 < (q:ℝ) := by positivity
  simp only [Nat.factorization_one,Finsupp.coe_zero,Pi.zero_apply,rate_formula hq,
    rate_formula Nat.prime_two,pow_zero,ArithmeticFunction.sigma_one,Nat.cast_one,mul_one,Nat.cast_ofNat]
  have hlog := log_lt_log (by norm_num : (0:ℝ)<2) hq2
  have htop : log (1+1/(q:ℝ)) < log (1+1/2) := by
    apply log_lt_log (by positivity)
    linarith [one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<2) hq2]
  have hl : 0 < log (2:ℝ) := log_pos (by norm_num)
  exact (div_lt_div_of_pos_right htop (hl.trans hlog)).trans_le
    (div_le_div_of_nonneg_left (log_nonneg (by norm_num)) hl hlog.le)

theorem two_dvd_ca {n : ℕ} (h : IsCA n) : 2 ∣ n := by
  by_cases hn : 2 < n
  · simpa using force_next hn h (by decide : 0 < 1) (one_dvd n) h.1 best_one
  · have : n = 2 := by have := h.1; omega
    simp [this]

/-- Records the two exact comparisons needed at each certified transition. -/
inductive Prefix : ℕ → ℕ → Prop
  | last (u : ℕ) : Prefix u u
  | step {u p v : ℕ} (next : Best u p) (gap : F u ≤ F (u*p))
      (rest : Prefix (u*p) v) : Prefix u v

private theorem proper_multiple {u n : ℕ} (hd : u ∣ n) (hn : 0 < n)
    (hlt : n < 2*u) : n = u := by
  obtain ⟨a,rfl⟩ := hd
  have h : a < 2 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left u h]
  interval_cases a <;> simp_all

private theorem prefix_mono {u v : ℕ} (h : Prefix u v) :
    ∀ {m n : ℕ}, 2 ≤ u → u ∣ m → u ∣ n → 0 < m → m ≤ n → n < 2*v →
      (m = u ∨ IsCA m) → (n = u ∨ IsCA n) → F m ≤ F n := by
  induction h with
  | last u =>
    intro m n hu hdm hdn hm hmn hn _ _
    rw [proper_multiple hdm hm (by omega), proper_multiple hdn (by omega) hn]
  | @step u p v hb hf _ ih =>
    intro m n hu hdm hdn hm hmn hn hcm hcn
    have hum := Nat.le_of_dvd hm hdm
    have hp1 := hb.1.one_lt
    have hup : 2 ≤ u*p := by nlinarith [Nat.le_mul_of_pos_right u hb.1.pos]
    by_cases hnu : n = u
    · have : m = n := by omega
      simp [this]
    have hdn' := force_next (by omega : 2 < n) (hcn.resolve_left hnu) (by omega) hdn (by omega) hb
    by_cases hmu : m = u
    · rw [hmu]
      apply hf.trans (ih hup (dvd_refl _) hdn' (by omega) (Nat.le_of_dvd (by omega) hdn') hn
        (Or.inl rfl) (Or.inr (hcn.resolve_left hnu)))
    · have hdm' := force_next (by omega : 2 < m) (hcm.resolve_left hmu) (by omega) hdm (by omega) hb
      exact ih hup hdm' hdn' hm hmn hn (Or.inr (hcm.resolve_left hmu)) (Or.inr (hcn.resolve_left hnu))

theorem finite_prefix_suffices {v : ℕ} (hv : 0 < v) (h : Prefix 2 v)
    (hcut : 65588 < log (2*(v:ℝ))) : OMA.R_oeis_a279609_R1.H1 := by
  intro m n hm hn hmn hsmall
  have hn0 : 0 < n := by have := hn.1; omega
  have hlt : (n:ℝ) < 2*v := (log_lt_log_iff (by positivity) (by positivity)).mp (hsmall.trans_lt hcut)
  exact prefix_mono h (by decide) (two_dvd_ca hm) (two_dvd_ca hn) (by have := hm.1; omega)
    hmn.le (by exact_mod_cast hlt) (Or.inr hm) (Or.inr hn)

end A279609Certificate



namespace A279609Product

/-- Read a block of 16-bit multipliers, least significant digit first. -/
def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, word => word % 65536 :: unpack k (word / 65536)

/-- The complete blocks of 64 successive factors recorded by `check_prefix_integer.py`. -/
def blocks : List ℕ := [
  0xc700c500c100bf00b500b300ad001100a700a3009d0007009700950002008b00890083007f0071006d006b00670065000d00610059000300530002004f000b004900470043003d0005003b0035002f0002002b0029002500030007001f001d0002001700130011000500030002000d000b0002000700030002000500020003,
  0xb0223001f021d020b020901fd01f701f301eb01e701df001d01d301cf000201cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d01390137013300170125011b01190115010f010d01070101000200fb00f100ef00e9000500e500e300df000300d30013,
  0x2903a100050397038f038b000d037703730371036d035f035b0359035500020347033d033b033703350007032b0329031d031303050301002502f902f502ef02e702e302dd02d702cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b023900030233022d,
  0x55d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c7002f04c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f04090407002b03fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a9,
  0x71f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d00350002060705fb05f305e705db05d505d105cf05cb05c9000305bf05b305ad05ab05a7059f059905950593058f058105770565,
  0x8f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b088308710869085f085d0859085308510841083f083308290827082308210815080f0805003d07f707ed07eb07e107db07d307cf07cd07c907c307bb07b50011079f079d078d078b0779003b0773076d0761075707550751074f074b074507370727,
  0xacf0ac100470abd0ab50aab0aa90a9f0a990a970a930a8b00130a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b0043098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d09070905,
  0xceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d00490b570b510b470b3f0b2d0b2900020b230b1b0b150b110b030af30af10aed0ae70ae50ad9,
  0xed10ec30eb90eb70eb100530e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f004f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf1,
  0x10c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f5300030f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed00050edb0ed5,
  0x12d112cd12c112bf12b912b512b312af1297128f127d1279127312710017125f12531247124112371231122b12291223121f121d120d11fb11f511ef11e7000b11d711d111c511c3000711ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e7005910c9,
  0x1511150b150514e714e314d514cb14bd14b714b1000214a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb006113df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130d130712fd12df,
  0x16ed16eb16e516e116db16d916d316cf16c316bd16b516af16a9169f169716931675166f166d166900671655164f1645163d163916331625161b161916151613160f1609160715f715d715cd15c515c115bb15b5159b15971591158f00651583157f157d156b15671565155f154915431541153d1537152b15291525151f1517,
  0x1915006d18fd18f518eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835006b181d1813180717ff17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d1741173317271723170f170916f916f7,
  0x1b471b411b3b1b371b311b2f1b251b231b051aff1afb1af300711ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b,
  0x1d991d951d891d871d7d1d7b1d751d711d691d631d5d1d531d4b1d411d3f1d391d351d231d211d1b1d091cf91cf31ce11cc91cb71cb51ca51ca31c991c8d1c8b1c811c731c551c4f1c4b1c451c3d1c331c2d1c2b1c271c191c131c091bf71bef1bd91bd71bd11bc51bbf1ba71b9d1b911b831b7f1b731b6b1b651b591b551b4f,
  0x1feb1fe71fe11fd31fbb1fb51faf1fa51f9d1f991f971f911f851f7b1f751f671f511f4b1f491f391f1b1f0f1f0d1f011efd1ef71eef1ee31edd1ecb1ec71ec51ec11ebb1ead1ea11e951e8f1e891e711e6d1e4f1e4d1e491e3d1e2f1e2b1e251e171e131e0b1e071e011df91df51de11ddb1dd71dc51db71db31da71da51d9f,
  0x2221221b220f2209220321fb21f521f1007f21e921e521dd21d721c721c121b521b321af21a1219721952185217d2173215f215b2159214f2149214121352113210d20ff20fb20ef20ed20e720e320c520c320b920b120ab20a12089207d2077206920652063205f2051204d20472033202d20292027201d201b20111fff1ff3,
  0x244d24432441243d2429241924170083240b240523f923f323ef23e323dd23d523c923c523bf23b123ad23a72395238f2383236b2363235923532351234523352333232f23292327230b2309230322f722ed22e522e122db22bd22b722a3229f229d229122872285227f2275227322672263224f224b22392231222b000d2225,
  0x266f2669266526592653264b263f263b2635262926272615260f260b260525f925f725e125d925cf25cd25bd25b125ab259f259d25972593258d25812573254f254b2543253d25312527251925132507250124fb24f724f524df24dd24d924d724cd24cb24c524bb24b524af24a1249b2485247f247d2479246b2467245f001d,
  0x28bb289f2897008b2881287528672861285d285b28512849283f283d28312821281f281b2813280d2807280327ef27e327d127c527c127b927b327af27a7279d279b2795277f27772773276d276b0089275f27552753274d273727352719271726f526ef26dd26d526cb26c926c326b326ad269f269b0002268f26832681267b,
  0x2b272b132afb2af12aeb2ae32add2acd2ac52abb2ab92a9d2a972a8b2a892a832a732a6d2a6b2a652a5f2a552a4f2a2f2a252a1d2a132a0129f329ed29e929e329d729d529c329bf29ab29a729a1299b298f298729832975296f29692965295d2947293f29232921291100032905290328f728ed28df28db28d928d528c128bd,
  0x2d9d2d892d712d652d612d4d2d492d432d3b2d1f2d1d2d072cff2cef2ce92ce32ce12cdb2ccf2ccb2cb72cb32cad2c9f2c932c872c812c772c692c592c572c41001f2c392c352c2f2c232c172c0f2c092bfd2bf92bf32beb2be72bcd2bbd2ba92ba52ba32b992b972b8d2b7b2b6f2b6d2b692b552b4f2b4b2b3f2b3d2b332b31,
  0x2fd12fcf00972fc32fb32fab2fa52f832f812f7d2f752f6f2f572f512f4d2f4b2f452f412f292f272f112f0b2f092f052eeb2ee72ed32ecd2ec32ec12eb72eb12ea52ea32e9d2e972e9300952e852e7f2e792e6f2e5b2e572e3f2e392e372e332e2d2e252e1f2e192e0d2e072e032e012ddf2dd32dc72dc52db52db32da92da1,
  0x320931ff31f731ed31db31d531c731c331b131a9319f31993191317f3173316d31673161315d314b314531433139312d3127312131193109310330fd30fb30ef30e530df30d730d130cb30c730bf30b930a930a3309530913085307d307930713067305b30593055303b303730293023300d30012ff92ff52fed2fe72fdd2fdb,
  0x34633457345534453437341b34193413340f340133fd33f133eb33d333cb33c133b933ad33a3009d33a13383337f33793373336b3367335f335b334733413335332f332b3325330732f932f332ed32e932d132cf32cb32c932b732b332ad32a7329f3299328d327b32773275326f326b3263325d325932353229321d32173215,
  0x36bb36b936af36ad368f368b366d366b366136593653364f364d363b363736353631362336113607360535ef35e735dd35d535c335bf35bd35b735a1359b3599358f358d3581357d357b35773571356f356535513541353b3533352d351d3517350934ff34f134e134d334c934bb34af34a5349d34973491348b3481346d3469,
  0x3941393d392f392939253923391d390138ff38e338e138dd38d738d538cf38c938c538b738a73899388f387d3871386f3865385f38573853384b38473841383538333821380b380537f737f337f137df37d537c937ab37a937a300a3378d377f37753761375d374f37493745373f371b37073703370136f736e936e336d136cd,
  0x3b9b3b893b813b7b3b713b5f3b593b533b453b393b2d3b233b213b1b3b113b033afd3af33aeb3ae53ae13ad53acd3ab73aa93aa53a873a793a6d3a673a633a5b00a73a513a4b3a313a2b3a273a1f3a153a133a0339fb39ef39eb39e539dd39cd39bf39bb39b339af39a739a1399b39953991398b3983397d3979396b395b394d,
  0x3dbb3db53daf3dab3d9d3d973d913d853d7b3d793d753d733d6f3d433d3f3d373d333d2d3d213d1f3d1b3d193d0d3d033cf73cf13cdf3cdd3cd13cc73cbf3cb53ca73c973c893c853c713c6b3c653c5b3c533c4f3c433c353c293c1f3c173c113c0d3c013bff3bf53be33be13bd73bd13bcb3bc33bb93bb73bad3ba73ba53b9f,
  0x403f4031402b40254021401b3ffd3ff13feb3fe93fdd3fd33fcd3fbf3fad3f913f8b3f7d3f793f673f653f5f3f5900053f413f3d3f3b3f373f0d3f0b3eff3eef3ee73ee13edb3ed73ec93ec53ec33ebf3ebd3eb93ea100ad3e873e813e773e653e633e573e413e333e2f3e293e233e1d3e113e0f3e093e053df33dcf3dc93dc1,
  0x42c542b5429d42974291428942854283427d42734261425b425542534243422f42294223421f42194207420541f941f341ef41e741cb41bf41bd41b741ab4193417b4177416b41654159413f413b41354133412141154111410b410940f940f740eb40df40db40bd40b740b140a940a340914087406d40674061405d40454043,
  0x45134511450544fb44f944db44d744c944bf44bd44ad44ab44a544a1448f448300b5446f4465445944534451444b4445443f443b442944234417440b440943f943f143ed43eb43e743e143cf43c743bd43b543af43a943a54393438d438b43694357434f43394337433343274325431f430f430700b342f142e342dd42d342cb,
  0x4771476f475d4751474d474b47394735472f472947234717470f470546f946e546df46d546d346cf46c946c746b146a9469d468d468b4681467f467b4679465d46454643463d4639463346274625461346094603460145f745f545ef45e345d945c745bb45af45ad45a3458f457f457d4577456145554553454945414531452b,
  0x4a394a234a1d4a0f4a0349e749e549e149df49d349b549ab49974973496d4969496349554945493d4937492b491f4919490d490348f748ef48e548cd48b948a1489b48974879486d486b485b4859485548470002483d4831481d48194813480b4807480147fb47ed47e147dd47cb47c347bf47b147a54799478947874783477d,
  0x4c794c734c674c614c574c554c4b4c334c2d00bf4c214c1b4c154c0f4c0d4c074c014bf74bf14be94be54be34bdf4bdd4bd94bcb4bbf4bbb4bb54bb34bad4b854b774b6d4b654b594b494b434b3b4b314b254b1f4b134b0d4b0b4b074aef4aed4adb4ad54ac54ac34ab14a8f4a894a874a8100254a7d4a6b4a5d4a574a454a41,
  0x4ed74ed14ecd4ec14eb54eb34eaf4ea14e9b4e954e914e8b4e854e794e674e5f4e534e4f4e3d4e374e354e2b4e1d4e194e174e0b4e054dfb4df94ded4de14dd74dcf4dc900c14db34db14d9b4d954d8d4d834d814d6b4d654d594d514d414d334d2f4d294d274d1b4d0f4d054cfd4cf34cf14ce74ce14ccd4c994c934c8d4c7f,
  0x5189517951715149514751355125512351175111510d510b510700c550fb50ef50ed50e350d550c950b750a1509f5093508350775071505350475045503f50355029501d501b50034fff4ffd4fdb4fd94fcf4fbb4fb74faf4fa94fa54f914f874f854f814f7b4f754f6d4f674f634f494f3f4f2d4f254f194f094f074efb4ee9,
  0x53f353ef53e953db53b953ab539f53995395538f5387538353815363535d534b5347534553415323531d531552ff52eb52e552db52c952c752c352bb52b152ab52a500c7529d5297529352815273526d5261524b524552435227521f521b521952155213520951f751f551e351df51d351cb51c151b951a751a351a15197518f,
  0x56395633562f562356175615560f560b55fd55f355ed55e755d955c955b755b155a9559755855579556f55675563555b5551554f553d5539552b5527551b550d550754fd54f754eb54e954df54d154c554b354a9549d5491548f5471546d546b5461545f5455545354495441543b54375435541954135411540d53ff53fb53f5,
  0x58bd58b558ab58a958a35897588d587b5873586f586d585d585b5855582d582b58275815580f580d580357ef57e557d357d157c557b557af57a957a15789577d5777576d5761575f574d57475723571f5713570b57075705570156ff56f356e756d556b156ad569b568f568d5689568356755671566b565f565d564d564b563f,
  0x5b255b1f5b195b0f5b015afd5afb5aef5ae55ad35abb5aa95aa35aa15a9d5a955a855a7f5a775a675a5b5a4d5a3b5a2f5a295a1f5a175a135a115a0d5a0159ff59f559f359ed59e959e359db59d159bd59b359b1599f59995989597b5975595d5957594d594b59455921591b5917590358ff58f958f158df58d558d358c758c1,
  0x5da35d955d795d6d5d675d655d5b5d555d4f5d475d415d3d5d315d195d175d135d0b5d055cf95ced5cdd5cd75cd100d35cc95cc35cbf5cbd5ca75c895c875c7d5c775c755c6f5c515c4d5c4b5c475c395c335c2f5c295c1d5c0f5c0b5c095c055bfd5bf35bf15beb5bd55bc95bb15ba35b975b875b795b675b4b5b495b3d5b2b,
  0x6037602f602360115ffb5fe75fe35fd55fcf5fc55fbd5fb35fa15f995f955f7b5f775f655f635f5d5f575f475f3b5f355f335f275f115f095efd5ed95ebb5eb75eaf5ea55e9f5e8b5e855e755e735e695e575e495e455e395e315e2d5e2b5e275e215e1b5e135e0d5e075dfd5df15deb5ddd5dd75dd35dc75dc15db95dad5da9,
  0x62dd62db62d762d562ad62a5629f629b6295628d62836265625f62536251624b6241623b62276221621d6217620961ff61f161e161cd61c961c761b5619d61936191618b61876179616f615b61576155614b6139612d611b6113610f0011610960f560e960df60d960cd60bf60bb60ad609d608560796073606b6065605f6053,
  0x65576553654d654b653f6539652f65216511650b64f964f764f1002964db64c964c764c164ab64a3649f6493648d648564756467645d644f644964436439642b64276421641564096403640163f563ef63eb63e963d963c563c163b3637f637d63776371636d6367635f634f63436341632f631d6317630d630562ff62fb62e9,
  0x67df67cd67c167bd67ab00df6791678567816779676f675b67516745673f673767316727671f67196713670366f566eb66e366d166cd66c566b966b5669b66976695668b66890007667d66736661665b664d66476641663b66316629661d6607660165ff65fb65f365e365c565b965ad65a565a16593658f658d657d6571655f,
  0x6a676a4b6a3d6a376a2b6a0769f769e569e369df69d369c569c169bb69b569b369a36997698969836971696b6965694f694969476943692f69296917690d690b690168ff68ef68ed68e168d768d168c568bd68b1689f689968876871686b68696863685d68596857684d684b6845683f683b6839682d681768116809680367e5,
  0x6cf56ceb6ccb6cc76cb36caf6ca96ca16c9b6c976c916c8f6c836c7d6c776c736c676c656c5f6c5b6c596c556c356c316c2b6c296c196c056bff6bef6be16bdb6bbf6bbd6b9f6b956b936b896b876b756b5f6b596b5700e36b416b396b2d6b276b236b116b0f6b056ae76ae16ac96ac16aa36a936a916a8d6a876a7b6a756a69,
  0x6f856f836f7d6f796f656f616f536f4d6f3d6f2f00036f1f6f176f116f0d6efb6ef96ef36ee96ee36ebf6ebd6e9f6e956e936e896e816e7b6e776e756e456e3b6e336e296e176e156e036df76ddb6dcf6dcd6dc36dc16db76db16da56d996d936d7f6d7b6d736d616d5d6d4f6d3f6d3900e56d316d2b6d276d256d0f6d0d6cfd,
  0x71e171db71d171cb71c971c371ad71957187718371697163715f715d71597151713371217115710500e970ff70f970ed70e570cf70c770c370bb70ab70a57091708d708770797075706370577051704f703970337027701f7019700f6ffd6ff76ff56ff16fe96fe36fd76fd36fcd6fcb6fbf6fbb6fb56faf6fa36f9d6f9b6f8f,
  0x748d7489747b746b745d7441743f7439742d002b741b741573f373e773e573df73c973c173bd73ab739f7393738d73857381737f7361735b7357733d732b7321730d730372fd72f572ef72e372d972d772cd72cb72c772b372a3729b7295728f727f72777271726772557243723b722f7225721972177211720771fb71f571ef,
  0x7735772d7721771d771b7705770376f176df00ef76db76c376b776b5769f768b76857673766f766976637655763f763d7633762d7621760f760375fb75f575eb75e575d975d175bb75b975b575a775a1759d75977591758b75897577756b755f754d753d753b7525751f750774fb74e774e174dd74b974b774b174ab74a7749b,
  0x79c979b779b179af79ab79a379937991797379697967795d7957794b793f7939792b79257907790178fb78e578dd00f178d978d378bf78ad78a178977895788b7885788378797877786d786178597853783d7835782b7825780777f977f377ef77e977e177d577cf77c577b977b377ad77a777817771775f775d7759774b7741,
  0x7c697c677c497c377c317c1b7c197c077bfd7bf17bef7beb7be97bd37bc77bb37baf7ba97ba17b9b7b8b7b777b717b5f7b557b4f7b3b7b377b357b2b7b1d7b197b177b017af97af57aed7aa57aa17a9f7a9b7a937a7d7a697a657a5f7a597a577a4b7a2d7a277a237a1b7a157a117a0f7a0579ff79f779f379d979d579cf79cd,
  0x7eeb7edf7ed37ebb7eb97ead7ea77e9d7e9b7e917e7d7e797e737e717e6b7e677e617e557e477e437e417e357e2f7e2b7e297e057e017dfb7ded7de97dd57dcb7dbf7dbd7db77dad7d9f7d8f7d8d7d777d757d637d597d537d4d7d457d3f7d3b7d397d337d1d7d1b7d097d037cf77ced7ce57cdb7cd57ca37c937c8b7c817c73,
  0x815981538143813b8131812f811d8119810d810580ff80f580e780e180db80d780cb80c980bd80ad80ab80a58095808f808d80778065804b80478041803f80238021801d8015800f800b80037fed7fcf7fcd7fc97fc37fb57faf7f8d7f877f797f6d7f637f617f5b7f4b7f437f3d7f397f337f317f197f157f137efb7ef77ef1,
  0x83d583cb83b983b183a7838f836f83698365835d835783538351834d8341833f83358333832d83298321831b830b00fb82fd82f982f182df82d582cf82c782bd82b582b1829382858281827b826f8261824f824982458243823f823382318225821f82158209820781df81c781bb81b381af81a7819d819b8189817f817d815f,
  0x86758663864d8641863f8639862f86218617860f860985ff85fd85f985eb85e185db85d585d385cd85b785a985a585a38587857b856f856d8563855d8551854f854b850d850984f784f184ef84e384cd84af84a984958491848b8483847784658461844f84478441843b8425842384138411840583ff83ed83e983e783dd83d7,
  0x890b890988fd88f388ed88eb88d388cf88a5889388918885887b8867886188518843883d88378821881f881b8819880387f787dd87cb87c787c5000287bb87b387a987a1878f8785877f87778771876b875b875987478735872f872b871f871d871786f586ef86e986d786d186cf86c586c386b786b386a786a586998687867d,
  0x8bd98bd58bbb8baf8ba98ba38b938b918b5d8b578b218b138b0d8b098b078af58af18ad78ad18acd8acb8ac78ac18ab58ab38aa38a858a798a778a6d8a5f8a5b8a4f8a498a418a358a238a198a0b89ff89fb89f589ef89db89d189cf89c389b989b3899b899589818963895789510101894d89458939892d89278923891b8911,
  0x8e798e758e738e698e638e518e258e1f8e158e018df78df58ddf8dd98dd38dcb8dc58db58dad8da78d9b8d918d858d798d718d5f8d5b8d418d378d298d238d0d8d0b8d018cf38ce98ce38cdd8cc58cb18cad8cab8ca78c9f8c998c8f8c898c818c7b8c6f8c5d8c538c478c3b8c398c278c1d8c178c0b8bff8bfd8bf78be18bdb,
  0x90c190b990af909d909b9095908b90859073906d9053904f90439041903b90379031902590239017900d90078ff98fef8fe18fd58fc901078fb98fb78fb38fad8fab8f9f8f998f8d8f838f718f698f658f598f538f4b8f458f3f8f2d8f238f1d8f158eff8ef78eeb8ee78edb8ed38ecf8ec78ebd8eb18eaf8eab8e918e8d8e7f,
  0x93559343933d933b931f93199311930b930192f392e792d792d592cb92c592c392bf92b992ad92ab92a19299928d92879283927d92759271926b925792479241922f92219215920391f991f391f191ed91db91d991c991c191bd91bb919d91999185917b916791619151914f9145913d913391279113910390fd90e990df90c5,
  0x963b96359631962f961f95f995e9001395e395cf95bd95b995b795b195ad959f959b958f958995819575955f955d9557954b95399535952d9527952195179509950594e794e194c394b594a5949f9497947b946d946994679463944f944b9445943f94139409940193f793ef93e593dd93d793c793b593b393a7939793959373,
  0x98c998c398bf98b998b198a7010f988798839881986f986b98519841983b982f98299815980b9809980597f797eb97d997d397cd97c397b797b197a597939787977f976f975d975b975197499743973997379733972b97259715970f970d002f96fd96fb96ef96e596d396d196cb96c196a996a796a1969d968f9665010d963d,
  0x9b6f9b639b599b519b459b359b2f9b279b1d9b179aff9af79af39aeb9acf9ac79ac39ab79a9d9a919a8b9a7f9a759a619a579a559a4f9a4b9a259a1b9a139a0f99fb99f199e599d799cd99cb99c799bf99af99ad999b999599919985997d9953994999479941993d993b99319929991f9917990d98fb98f998f598e398dd98cf,
  0x9e2d9e279e239e179e0b9df19ded9deb9de79dc39da99da59d9f9d979d619d5b9d559d3d9d319d2d9d279d159d019cfd9cf19ce99ce39cd99cd79cc19cbf9cbb9caf9ca39c9d9c97000b9c7f9c679c659c5f9c4d9c499c359c2f9c2b9c239c119c019bf99bdd9bcf9bcb9bc59bbd9bb79bb19ba79ba19b9f9b959b939b8d9b77,
  0xa0d9a0c9a0bda0b7a0b5a0aba09da099a079a075a061a05ba057a04fa03fa039a033a021a00da0019ff59feb9fe59fdf9fc79fc19fb39faf9fa39f959f919f8f9f899f7d9f779f739f6d9f6101159f539f439f3b9f379f2f9f239f059efb9ef99ef59ebf9ebd9eb39ea19e959e8f9e879e819e6f9e5f9e539e519e479e3b9e33,
  0xa355a351a349a331a32ba321a31fa309a301a2f7a2d7a2d1a2c5a2bba2b3a2afa2a9a29ba295a291a28ba289a283a27da279a26ba24da247a243a231a22fa229a223a213a207a1fba1eda1e3a1c5a1c3a1b7a1ada1aba1a5a18da187a17da175a153a141a135a12fa129a11ba111a10fa10ba105a0fda0f3a0f1a0e5a0dfa0db,
  0xa5a9a5a7a5a3a59da597a58ba585a577a56da561a55ba553a543a53ba535a52ba529a511a4ffa4f3a4efa4eda4e1a4d5a4d1a4cba4c5a4c3a4b9a4ada49ba493a475a469a463a459a457a44da43ba427a423a421a41da40fa3ffa3fd0119a3f1a3e7a3e5a3e1a3dba3d5a3c7a3b7a3afa3a9a3a5a39fa397a387a37ba379a373,
  0xa81da80ba805a7fba7eda7e3a7d7a7d1a7c9a7bfa7b9a7b1a7aba795a793a76fa76ba765a759a757a74da745a72da729a723a715a70fa6ffa6f7a6f1a6e7a6dfa6d5a6cfa6cda6c9a6c1a6bba6b5a6aba699a693a691a673a65da651a64ba649011ba63da625a60da603a5fba5f7a5e9a5e3a5dfa5dda5d9a5d3a5cba5c5a5c1,
  0xab0dab0bab07ab05ab01aaefaae9aac9aac5aabfaaabaa95aa8daa83aa81aa71aa6baa5daa59aa57aa4daa47aa3baa39aa35aa17aa15a9fda9eba9dfa9d9a9c1a9bba9b1a9a3a993a98ba987a985a97fa943a939a937a931a91ba913a907a8fda8e5a8d7a8c7a8c1a8b5a8a9a897a88fa87da86da85fa855a83ba837a82ba829,
  0xaddbadd5add1adcbadc3ada5ada1ad81ad65ad5fad5dad53ad45ad3fad05acf9acf7acf1acedacebace7ace1acd9acbdacafacabaca9ac9dac93ac8bac7fac63ac61ac5bac57ac4fac45ac39ac37ac27ac1bac15ac09abfdabfbabf5abf1abddabd7abd3abc5abc1abbbabb9abafaba7ab9dab89ab73ab71ab5bab4dab19ab11,
  0xb07db07bb069b053b051b04bb047b041b03fb01bb015b005affdafd5afcfafbbafb7afabafa3af9faf99af8baf7faf75af6daf5daf57af4faf43af33af2baf27af13af09aefdaef5aee9aee5aee3aed1aec5aeb9aea7ae9dae9bae8fae8bae71ae6bae67ae61ae59ae4fae4dae49ae2bae23ae13ae05adffadf9adf5adf3ade7,
  0xb33fb32db327b31db311b309b303b2ffb2fdb2f9b2d3b2c7b2c3b2bdb2b7b2a9b28bb281b27bb26db269b263b25bb249b23fb22d0125b21fb215b213b201b1f5b1f1b1e5b1ddb1d3b1bfb1b9b1b3b1a9b17fb179b173b165b15bb14db141b131b11fb11db119b111b107b105b0fbb0edb0e9b0e1b0cfb0cbb0bfb0b1b08db087,
  0xb61bb609b5ffb5fdb5edb5e7b5dfb5d5b5bbb5afb5abb5a3b599b58db587b579b573b56fb569b567b54bb53fb52db50fb50db501b4f7b4e5b4e3b4ddb4c7b4c1b4bfb4b5b49db495b48bb477b46bb467b465b45bb449b443b43db435b417b413b40db40bb3f9b3edb3e3b3e1b3cbb3c5b3a5b39bb393b387b381b37db377b345,
  0xb8ebb8d5b8cdb8c7b8c1b8bdb8b7b8afb8a5b893b885b875b867b855b839b82db82bb827b821b819b813b80fb807b7f5b7efb7d3b7d1b7cbb7c1b7a9b795b791b76db755b747b735b729b71db713b70db705b6efb6edb6e3b6e1b6dbb6d7b6b3b6b1b6a5b69fb69bb687b683b66fb663b65fb659b657b647b639b633b62fb629,
  0xbb69bb61bb5bbb4fbb4bbb43bb3dbb2dbb27bb1fbb09bafdbaf1bae3baddbacbbac1babfbab5baafbaa3baa1ba7fba7dba79ba65ba61ba5fba55ba53ba41ba2bba29ba25ba17ba0dba07b9f9b9efb9e7b9ddb9d1b9cbb9b7b9adb9a7b9a1b999b993b98db989b983b963b951b947b93bb939b92fb91db91bb915b903b8f9b8f7,
  0xbe5bbe27be25be21be15be09be07bdefbdebbde3bdd1bdcdbdbbbdb3bd9dbd9bbd95bd8fbd8bbd71bd6bbd67bd61bd5fbd59bd4fbd41bd35bd1dbd19bd17bd0dbcffbcf3bce1bcd5bcd1bcb9bcb7bcabbc99bc8fbc83bc77bc6fbc5dbc45bc41bc3bbc33bc23bc1dbc03bbf9bbf7bbedbbdbbbcfbbc9bbb1bb9dbb97bb91bb6d,
  0xc0d9c0d7c0d3c0bbc0b5c0b3c09bc091c07fc07dc06dc065c047c03bc037c031c02fc029c019c013c011c005bff3bfe3bfe1bfddbfd5bfcfbfb9bfadbfa1bf93bf8dbf89bf87bf7bbf71bf6bbf5fbf5dbf4dbf39bf33bf0bbef9bef3bee7bee5bedbbed9becfbeb7beb5beb1bea9be9fbe93be8dbe8bbe7fbe79be75be6fbe5d,
  0x133c371c367c365c34fc349c347c325c317c313c311c307c301c2ffc2e3c2d5c2cfc2bdc2b3c2a7c29fc293c28fc289c27dc27bc277c25dc253c24dc24bc23fc22fc221c211c205c203c1ffc1e7c1e1c1dbc1cdc1c3c1bdc197c18dc18bc181c17bc179c173c15bc149c145c137c133c12bc119c115c109c103c101c0f1c0ef,
  0xc641c635c623c613c5fbc5efc5dbc5d7c5c3c5a7c5a1c59fc59bc595c577c575c56fc56bc55fc551c547c541c51dc51bc509c4f7c4f1c4ebc4d3c4cfc4c9c4bbc4b7c4a5c49dc499c491c487c473c46fc461c457c455c437c433c42dc41fc401c3efc3e9c3e3c3d3c3d1c3cbc3c7c3bfc3b5c3adc3a7c39dc395c385c383c37f,
  0xc8edc8e7c8e3c8ddc8dbc8d5c8cfc8b7c8a1c8950137c893c88fc88dc881c86bc857c853c83fc839c829c827c81dc811c803c7ffc7fdc7f9c7e1c7d5c7cfc7c1c7bdc7bbc7a5c77fc775c773c767c763c757c739c731c72dc71bc719c70dc707c6f1c6ebc6ddc6cdc6cbc6b9c6b3c6a9c6a1c697c691c685c665c659c655c64f,
  0xcb65cb63cb59cb53cb3bcb35cb290139cb17cb09cb05cb03caedcae5cad9cac9cac3cabbcab5ca9fca9dca93ca8dca7fca75ca73ca69ca5bca55ca4bca39ca37ca25ca09ca07ca01c9ebc9e3c9dfc9d9c9cbc9bfc9b5c9afc99dc997c98fc989c97dc979c96bc95fc953c941c93dc937c92fc91fc919c917c911c905c8f9c8ef,
  0xce4dce47ce2fce21ce15ce0bcdfdcdf7cdf1cde7cde5cdd9cdd3cdc1cdbbcd9fcd97cd93cd81cd67cd63cd5bcd57cd51cd49cd3fcd3dcd31cd25cd1fcd15cd09cce9cce5ccd1cca7cca3cc9bcc91cc8bcc89cc61cc59cc4dcc43cc41cc2bcc23cc1dcc19cc0dcbffcbe9cbddcbd7cbd5cbd1cbc3cbb9cbb3cb9fcb99cb87cb71,
  0xd0ffd0e7d0cdd0c1d0bdd0abd0a3d09fd099d085d081d06fd069013dd04fd04bd03dd033d021d01fd015d013cff7cff1cfefcfd1cfcdcfc5cfb5cfb3cfa9cf9dcf9bcf89cf7dcf79cf6dcf65cf61cf5fcf55cf4dcf3bcf37cf19cf0bcf07cef5ceedcee7cee3ceddced7cec9ceb7cea7cea5ce99ce93ce8fce7dce7bce65ce51,
  0xd3b1d3a5d397d393d387d37bd375d369d355d34bd343d32bd321d315d2fdd2fbd2f1d2e9d2e3d2c7d2bfd2b3d2a7d2a3d29dd28bd289d283d27fd279d265d261d259d247d23bd235d21fd217d211d20dd1ffd1e3d1d7d1d5d1c3d1bdd1b1d199d195d187d181d17dd177d171d16bd169d15dd159d157d141d12fd12dd117d103,
  0xd661d65dd655d643d631d62dd60fd603d5fbd5f5d5efd5dfd5c7d5c1d5b9d5b5d597d591d58bd577d567d565d55fd559d549d537d535d531d523d51fd513d50dd50bd4f9d4f5d4e7d4e3d4e1d4ddd4c5d4b1d4abd4a5d495d493d48dd489d483d481d469d463d45fd459d44bd43bd433d42fd427d415d40fd405d3fdd3ebd3c9,
  0xd94fd945d943d939d933d925d91bd8fbd8f5d8e9d8d7d8cdd8bfd8add8a1d891d88fd873d867d855d84dd837d82fd82bd829d825d823d811d7fbd7dbd7d1d7cbd7bdd7b3d7b1d7add7a7d7a10035d783d77bd76bd757d74dd745d73fd727d721d715d711d70bd709d6edd6e1d6d9d6c7d6c3d6bdd6afd6a5d69dd687d685d67b,
  0xdbcbdbc7dbb9dbafdbaddb91db8fdb85db73db6bdb67db55db43db3bdb31db25db23db1ddb17db11daf5dae9dae7dac9dac3dabddab3da9fda8dda7dda7bda77da71da5fda5dda59da51da3fda29da23da1dda15da0fda0bda09da05d9ffd9f7d9f1d9ebd9d3d9b5d9a9d9a5d99fd991d98bd981d979d973d96fd96dd957d951,
  0xde59de4fde4dde41de3dde3bde29de19de0bddfbddf5ddeddde9dde7ddcfddcbddc5ddbfddabdda1dd9bdd89dd87dd7ddd6fdd69dd5fdd57dd53dd39dd35dd23dd17dd15dd0fdcf9dcdfdcd5dcd3dccfdcc7dcbddcb7dcb5dca9dc9fdc9ddc99dc93dc85dc7bdc75dc6fdc61dc51dc49dc3fdc39dc31dc27dc0ddbf7dbebdbcd,
  0xe101e0f9e0f3e0e3e0d7e0d5e0b9e0b7e09fe095e08fe07be071e053e045e035e02de027e01de017e005e003dff3dff1dfd5dfc7dfc3dfb7dfb5dfabdfa3df99df87df85df73df69df67df5bdf55df4bdf3ddf37df33df2bdf1fdf13df09df01def5def1dee3ded7ded1decddea7dea1de9dde97de83de7dde77de6dde61de5b,
  0xe377e375e369e363e35fe357e351e34de33be339e329e327e323e311014be2ffe2fde2f3e2d9e2d3e2cde2c9e2c1e2bbe2afe2abe29de287e279e275e25be257e243e23de22de22be219e203e1fde1f7e1efe1e5e1d1e1cbe1c1e1bfe1bbe1b5e1ade197e189e183e17fe177e171e16de161e159e14fe143e135e131e129e125,
  0xe675e66fe663e657e653e63fe639e629e621e61de61be615e611e609e5cfe5a5e5a3e593e58be585e575e56de567e557e54be545e53fe537e525e521e507e4f5e4ebe4e9e4d3e4cde4c7e4b5e4afe4a9e48fe471e46de455e453e449e447e43be431e42be423e419e417e40be401e3ffe3fbe3e1e3d1e3c9e3c5e39fe383e37d,
  0xe8ebe8e5e8e1e8dbe8bde8afe8a9e8a5e893e879e875e869e851e84fe84be83de837e833e831e81be819e80fe807e801e7fbe7f1e7e9e7dfe7dde7d7e7cde7c5e791e789e77fe76be767e761e755e753e749e747e73de72fe71fe717e70de705e6f3e6efe6e9e6e3e6d5e6cbe6c5e6bde6b7e6ade6abe695e68fe68de683e681,
  0xebc1ebb7ebb1ebabeb9deb85eb81eb6feb63eb61eb5b0151eb3feb39eb31eb09eb07eb01eaf5eaebeae5eadfeacbeac7eac5eabbeab9eab3eaadea89ea85ea7dea71ea6dea5fea4dea43ea35ea2fea19ea11e9efe9e7e9d7e9b9e9a1e995e98fe983e97be969e963e95fe951e94be93be933e92de917e915e90fe90be903e8ed,
  0xeeabeea3ee81ee7bee73ee67ee63ee4fee49ee21ee19ee0fee09edfbedf7edf5edf1ede5ede3edd9edd7edc5edbbed95ed8bed79ed6bed65ed5bed59ed55ed41ed3ded37ed2fed1fed11ed07ecf5ecf3ece9ece7ecddecd7eccfecc9ecc3ecbfecb9ecadec7bec6fec69ec5dec51ec4dec29ec21ec1bec0bebfdebedebdfebd5,
  0xf18df17bf175f155f13df137f121f11bf115f107f0f7f0f1f0e9f0e3f0d9f0d3f0cbf0c5f0bff0bbf0adf0a9f0a3f08ff079f077f071f06bf067f04ff047f043f035f02ff02bf01ff01df017f001efe9efe1efdbefc5efc3efb3efadef9fef9bef95ef93ef71ef6bef63ef4def45ef2fef27ef1beef1eee1eedfeed5eec9eec1,
  0xf475f463f455f44bf445f42bf425f421f413f40df409f403f3fbf3d7f3d1f3c1f3aff38ff38bf377f373f367f35ff35bf359f341f319f30bf305f2fff2f9f2eff2edf2dbf2bff2bdf2b9f2b3f2b1f2a7f293f281f277f269f265f25ff257f241f23bf233f227f223f21df21bf20ff209f1fdf1edf1e7f1d5f1b7f1aff1a5f193,
  0xf769f763f755f751f74ff743f731f72df70ff709f6ebf6dff6ddf6cbf6adf69bf697f689f67ff679f667f661f65bf653f637f635f60df60bf607f605f5fbf5f9f5dbf5d1f5cff5c9f5b7f5b1f599f595f58df583f56bf563f551f547f535f529f521f517f50bf503f4edf4dff4dbf4c3f4bdf4aff4a9f4a3f499f48bf485f47f,
  0xf9a9f9a3f99df977f971f96df961015bf95ff94ff941f93bf937f931f925f91df911f8fff8f9f8eff8e7f8ddf8d7f8d1f8cbf8c9f8b7f8b3f8abf8a1f89ff88df881f87bf877f871f86ff865f863f859f847f835f82df827f821f80bf805f7fff7f1f7ebf7e7f7d3f7cff7bdf7bbf7b1f7a5f79ff79df791f787f781f779f773,
  0xfccdfcc5fcb5fca7fc9bfc97fc95fc79fc73fc6dfc65fc61fc59fc4ffc43fc41015dfc37fc29fc01fbf3fbe9fbe3fbc5fbc3fbb7fbb1fb93fb8ffb7dfb75fb4dfb47fb3ffb2ffb2dfb1bfb17fb0ffaedfae7fadffad9fabdfabbfaabfa9dfa99fa97fa7bfa6dfa5bfa51fa43fa3ffa25fa21fa13fa0dfa07f9fdf9e9f9cdf9b9,
  0xff9dff8fff8bff85ff7fff71ff65ff5bff4dff49ff2fff2bff1dff0dff07fef5fef3fee9fed7febdfeb3fe9ffe9bfe95fe93fe8ffe7bfe75fe69fe63fe5ffe57fe4dfe4bfe41fe2ffe27fe1dfe09fe05fe03fdf3fdebfde5fdc9fdb7fda9fd9ffd99fd97fd85fd7bfd6ffd6dfd67fd55fd51fd31fd2bfd19fd0ffd0dfcfbfceb
]

def multipliers : List ℕ := blocks.flatMap (unpack 64) ++ unpack 7 0x2fff1ffefffd9ffc7ffa9ffa7

theorem transition_count : multipliers.length = 6663 := by decide +kernel

-- Compare the exact product with the endpoint used in the real-variable proof.
theorem terminal_product : 2 * multipliers.prod = 0x93baddcfa569b3870967bb2dd62e9967d4c02c95b2c7cec93c6b60df299f3c398dff499cec6f995db6916345d121cb0a676bbc464e304300405407e7606dfe5fbd699ccf2cf269f736f564b367880dd50ac0221ada73b1ad29b8df6772fd54a6688a3ec88edc3c9de00463df34df50e03541989a1fb624c278fc19edae95f99c2dbaa7e2a41dd57f1a001c2d64a9238eef9433a1eee55b0cdd1c3b2ca3b0326d777e6f10efc2951d9c2a75c6b4702fa9b1a6e3e72d3c3ce0fc8e5eb3e1c262b0cda171f6794ad6537079c50d007b661ea78b5c174c0cfcb375d0c0f537638352083b57175e40226dbe0d89937d179738fcf00ed99136275b0a9cc413f58ab61c62c591c361a3d1f553d3db7177281f507ff069c582ed9561642ecebb255b174721970136fde5fcb980cb628f5752be24febea529c3b0651fc44eef7c0c83ba884ce6a7f6275b098f5c5eeebec4051735cb129c60235ee7f74cbf3a561e3138f4bd117ea4107a4a3ae928495e7e491a05f81881758457f712d7e7a651c780dc51a7eeca5c3704a66385ad1f5db0a2294c94c372cb82eb6cdc3677abba0c5803fe09592f09734e878e86bda5af6c7d59bc2f449e6084c2ee977c8e99f08b169524c5994334474b38d48dbec2473286fe0a9973e2db171656cd918896d1ef13b7ae343f0cf49e8eba11260dc9154791c8ee72cdfea8a3aaf9145b64e46a5c230d08294524b3ee3ebe69871a6e2b7305f4123ca7254ad040631e60fb3c823dd92d8766b36096995318a38dc17750d56e67deb83878e3f7fc43b09e714c91dbeb743367cebefd89dec46b9ddc25bd8ae687d03bbdbadf2d860d85716ba53d403b1958ae8ceb84e3223cec26d54411a22c5e433b5c864c8b6c461dafe88faacde22430dc236c29eacf7f70b4c3d585fcef359e0088edf347cfee8dd3fef512c56f67e00f4d526fc8195485d889af71205a64859cf68a655ea05e39b9b008de25cb6479cb58f3163527f2f80ca178e22cd57b6721550cb2d96080bfa56d25195cf0effff1a2352789da073c417390928cbcc850db34e7738c78f01930355d372dd31bb4787c915630c3d4744b6baa74b2227f83b396235e8fc35d01ca8fb299d0b7b7227e7b876dbbe8140e63f707aa6e0cd29d00e6529a2eb50c7a98639f9c4613b9cd85f0db3a825f3f5a73934b3508c90967f10f7deba78b48a9134c56ea8929108946712227c182f0a0fba9c190bc2d6094a0025b2f03741605c152e999e68498270c13eaa74cd0e790cadb132f4c9d24465142ea1943ee2984ebff4b621cd899f00a2c8b7e333c49372b56fef5d8b623c64a48df71e8c81140dfd00be67f2a4a6821a25af8cbcd47172e699ee0352e15c093c0fe5dd993a6276cbad67127159cf2bc53d0cae2f7fc1230e6670fcf77ada8c1007b398744146eed53f7f3716218b8e88549e032e51e932457290517bc05ec6ea5bd20d762e011a6016ac4452f06621df7e2e9f5d21ef621997fd01a449dffebb3ed8dab3e2d585a48d1003f531af069dda988b26ab54ec6358ca9a520f32ca0b41b354c225ed658cfd715830f0ed5a87987ade4cf421e3ef381aca56e96d75fca61405196cbb751c12b19c72ba6abc7246a40e0368daed208f7ba94451bfa3dbb48d5f30f48dd9cfcbde77513efa56b71eefb94d6302b950bc495693f0f151f7a00af0be973621a413cbf40c73fe4e8321cb0d85fd3c633443060c97dc52dc56b010839fffe11def376bfc7b9dbc0292831785ddd5266f737975e9f0f16bbb0c1f160988ca40c36df907e5b965e2c3e10798338b403358072bf0c92c0a570f96fc13e73f4b09617c5affe04757e39302b426fc2fc59dd5a0ccf149530da54756ffa7464570b1828f1cc50ad28b3231cd05d0971e4f663c0e4d06b67250d657285afce51b37ac85846b2fea47a8710368a6c4809a1a39e3b05fa020d67ddb40f15052514b7d6cd59bc7653d9cffc81f11ba0b04663315786c4b1c4bd63e0450fbea25f1b3e472d3f50a4051925a867c98eb8aeb9b855795e5de22dd75211b4b235b07379ef3c1e707c6059daef7c5052f1b40c3312b5ca71bd5d8407a7eacb0ae0c003986b1c5a36eb2fd6b63a2061098b482261d955b6ad229a7fef6b17649707d4920bf287a97039ca773b27c0c75cfa14a55b63c23d3e841b0838901a5ff8de2e3be37d0b6af6dfdb5da938468496215f787aa10e8f89e327670e2d54619797105beeffe6d7795a698155c4be72cf816893713df71e0a09eb1bab4f2d3d21291546e2c7b6f8a3034b6da359a020ce0392b9e8f599ce6cd9724a1687b3ab2666ffd08c584528e60f4ef96b3785d0ef5bb952cc3fdce711a648308b8e10b36271649b2aa70108b055ccdd2683a518334f4324551974fedc1107090b406c12f68cd73e73d9f8711ec04390791bd6e721a7b06e2d331be865d71bdb20795f36c1c9f676532c09154f1eed28c15bb256b872ad7a573f846b9959e25d0da5c398900601c205d47450f0be1c0087d22a41e75d23a07e391da566f8500047e4f976ea1b5dd0b1536c354a62a1495b0ce7f43c3f8387277ba3fe488d4a63dfecbd08684f987dba41794104b036bb7e95e743c9a1a096ce6c0139569bab45eec7e7c1655ec7e11b5fe95c39b5d15c15b4be5b0763770d3657a9fe23b5ae6644218a6c47eacc9c9ded03ae986f7d4ff1ffb368125845caf2e828626067d21098696d1453a6c85e3953e9a1a20851a2f477d56b205d8079e293882ea8d05a189ee5bf4981a717a64c87e66a7f202304136f0df85fdb15ef6ab7a4020b06f0a7e9a20d07cc142a055ba577d6760f7408beed6f84ef10ad19ffd3921ac897a83f9c9d8089dc2138adcd2d97112339843c31196ca3ef93d5bc7376dac36b5d078624d3cd789be057bcb55d3000ae8e19566ddf09c9928749ff6643f0fc9a760548bc389d2d7267628ffef2f7952ea7d273d9cd85f352dd37a8cb4dcaac62a2a809893b929f02264c378b2dede776c5fb1de9cdab445c76aba7a392d53255aaad73657726254d943edc64a0854cfca4bb6f77286bb243b2aaa36dc8baa615ee41599630efbd8be1fcff548640cb9ddc00ae5d1d7976aa8ce17c652f0d5de44cef333d8bb7e0c2dcbaadc5a0cdeb4dd8143923324e74496498b9e8bea2e7fbe04913061931b9a2cd55a3c0f93c46b4103b7815d578bf5320c89046de01e193635564b7c2e5a579d33f053e23c42dbe864d785fd92c31cedff094ce83902ee0c96551bfec863ec09b61a54ca492d2abaf0bf73df9ebb6f735733c1cf1c396bdcdb22e2f19fb43817e45d7275b497f2cb6cee3e80c4f97f82c7dc71aa26cd643da379ebd6762fb6db40c25a2cd423c920b8a1ff2ef655d6ea853087f2ac1b2adaf099d4addc7f28f8847e8901b43a562815bb7ff9421dc004828391a8e3da8b525aa51031da1c4bfded790d805aa389e82a564d3cd1637610768857e9b90b091fab136ab8ad48ae46c3c3074cfa30db5b8e72d8233051fe7c87341e190d289a310e2c2b1b28b8a3ac5ea25a85f7c3f096fb13608c5272cabd08514a280a0fe4b8f6be95e1d1948c6bbd83f1636b05273961ea7faa5ed452dbfaad9a02a5d1e4546e22f6c58b8c30411a20925e9644d4be38d401d12132b476657eff39f79af320dec8052c598105187e00bd6eb009d41500dc9c7fd5c150edb58b92a3ad77864e4a8c7cc61ba0140bef548958359161710ae3a7cf98110bc4cef6a2345afbf826a4c8dfa6f04b15b4558b9208d6216e5141acd894fee595d9cba9ebd3e386f197da74953d6e8f9e6ce9505ded2dde3091ce779b64833ecb90376ce67f22f8ff7e49a9751440873141b03181ac45499a1d3717fc77c38ec15d26c34624cfef48919f96edff7b75a67bd17408f7fb571e5f35775ccd9a5cb8d33454266481a8ee24d31fddee96808494e34e1878052c24acd8448084266306efd6d9470d15f8e19822df2835c6136380a35983c7df4230af9abe7036b459364bf61280c92a696d29b93d2d3526e89ff12625e72d557e8c35ad4b07294ea3ede80580a7e700b2440f1931a085fa00c25b056137d601ebc3542f5d4ec0ae8b05f58b7c03c7da0b6acdcf581688f99a67f98097fd1f473eba0ed39c10afaf98136bf4d6717dfc141021fc061db347b19cef56ee5654aefedaa3e895d9ef5070a91d2866d69e12c1d2edc044080f0786ed665353a0e2718ac2d2c38f3d46c69647b2b65e27d849109cd187c3c602d88a08f1d8bf000116c770af749e6ec186dad5cd9703e6efb6b0572cf0a67a57986a47c8ba19f72c79063a6d3981055a4cd6c847dc206dda50d7f1d4bf6c1f72cb587e1873367b18010e4e87bde279387e2f7199138381fbc994b01c4ab68fb9929079dce1d7d27ae99c487b4acf95931747bee82b11a6335837ccfab4bea7ae8db451917e53db569c0f19a3f72c54cfc0ad8163a6dc89be816844f41d6930bed620fecd44bc694396119caa3c252ed641ba0dfeab00fc3682e57948d8cb62d3b3e88900c853ff36802cc35ddf78d7a6b6bab1715550044d8d49132637b952f791bf2183ef1e653a04b385b38b650ce6376e2c331f7dee94600d8f8f6feba370e39a357c372dbe41a3f530b2bb88148d4abd7c0d49e45c7c3be86f1ee95a39aa2b1eb808ba4f1e42fb093fe333aaebbbfd343009a688c222893c9ff80f921c39be262c9ac5fc204181a40a508e01f89df3e7624eee07d0dccb84fe6aa849525f75bc3cf269fc7c49ad9c74f7ef70856311ab1ab143b121d2ab59f1297fd0f197e59799feca3d067914cc6befe92badb290facf2d486616d18cb73d035d7d8f34d9eda8bbbe7314cd0dd5c32f5852a72d58b8135c5e2bd06606aa5e694bc4118d75d8d80cd26cc2981fdfc5be8b9c3fca5d20b06f52f6c9247006aa03326c00d6864b9d2a5d95033d13ab3c5fbd2a10e0cf11255c1a8be063fc8f705766e2d3b24a94ef02518153ce3f051b47e84000cd42a23a78f06bee17305a88c678278557d358f8cd29364a845af9692b445a3e32f6599ba28774025aa5fcf30f01981ee072e68cb93408283450b4120d630a74e96242d10ecb186321965dbc7aca32a32b5704f7b7edf4c6b45c26a311ff8963ef17f18fede3cbb4d534463d130e5d2d894268fddcfd9ee41cd5fde55a50892c27d6474a4ebaffbacddc5d8228f20dcccb4b617243e63c91337ff7ac5c1401914a3583959b8e9312b60d7f677a49db1513b26b910d134ddac67313d881f0a61b40da8c655978b9f6f715d6f6f908c2e945757892ad791cbd3c9f55d08588f5d97857c9b4e52ca6f6311d5f72f49f9ac8ab585cab0c5a80acd532eac5378482a38c40588d95e19c728ff5fcc963952d1be96188009d2dd4b4d9c1a2adf0b71946a1fafd4dc46333008e8a7222d8832418a6c18fe62f4e17eb0beef99a7b7638971e7d36ff9a9013f4d1d18daa93e259cec8ae3acfac81ebb3bd96811176e442bd1073c9d6183634eafff5a39ff4ec6526b881cf5db825be820a482e9598b65ad78d389f3a2fd4a44f6eb508e1c879f6b82c36a325fd4c0a8a60b594725daa74817f6fdbfb0f868460be5d8560e5e77ebb0d1cd338df93b373c6ef97788e5f1bd300d73b9deaca62029f5468d307feceb359b56a2ef7e77e2ab1ff0bd69df34dcfae4e20fb05f04fee1ce8c646683579acbf10a0e58a8d51be27385d40efaef44dfd263733899f174874539f6fc75037a66102e41900badbac84b3c1cba3b7a300ddb3187bd40dfc3bad4eec05eb45fc93377779e658e227c38dc99732a5dbfd4839e0d484d5a8c16f8feaa7c2c679a70eb0aac8ca9c4f64c2b63c61a46c4a5a4c820e5db497601f6ce16e05801c36bc3dfaae26a59381176020a78cfd2bf326f75602e93a064a675c19b358478ef4ca984a2711a9c38a385557a186b2f63e8c9be3fb126be0cbe9a1aaf2dafe033ff26c04b0e72a54c2095a52a59e2e0ec62dc400e2e1efe35c8711f2196908a8515f4794fb552ccfa1b108213b9da01a9b663ab660f7ca4543ab5d7a8744d6eddcbc5ec8d0edf8403220d977de8ad4ac6e54dd35b0ffaba3519eaf98966db028a24c76e8956a67a85493a3aa484d725335151839ed93547fe55df6b6d29006a08c6c0ea1b1c85849ce256bb1826b3409444f0aba9b8a7a11ebfae6935a7ea9da0523a537ca53a58d810f6388855a9b5191c2f09169d965b0c46482aa70490a75886109976b5f60b6f42dcce6789d977968eae8d8d0aa58d21a26a04e4f3e8f4a24532ec88fbdfa77a9a353a89457ea12eff44b7dfdf66523afcd13b3e9b8d1b529cb85decbba82a44f7c4e0aa690b98186079ddfea1838f448075c841dc581ffd28d5c818358088784c3c77a832c972e1c6f3a31a63f5a18ea91ba72a989776efedf98d30bf65c60f594a26159a291f8bb80f6d5412a0f8f591b431e03b862dda076cfb68f4ccae6389eadc7626f9bb7d18056793f25edbfdd4e826f439487e2d72da99a05110ff5570701aed793b8ff86721c26d5430e65dbdc7127e9366ff443dcfd03b88e6956fb7127ea74a636bdeae340f35297cd110580767e32743681ec1ea2ab955aa1e6810acc87a952b251c56985baba66da14a56895af8b010639a8dc6a8784fc1b8129d30b52ec1444369e373324ac08fee2a496e217e462860ea137c5649c181f691bcc2ed3380ba3052cfa1d2ff998df70d23f5bef5f14c386d919b56e02f0372590987f7dff462259d5114a9de1487ac4870eb30279c9bb45db4722df2bd1e28aec47b61245e8446952bfcc0babd4288b3e2d7fb2b85f18467ecd5f114b25ac05f2b1a417e2dddb25f16a21e95faf68e27a820c5f352ca0033ac8745a4382d97813ccf88900b1326e3b38d8fa965bee60b977931c040cb2f7ba2cfa3b5e470743414b48bd728c2da2eb455464a3c677a53ee68c0dd8632d299af4a7527e07a8b37c9b1ce1f89917722f8b05988817ffb363176490fde9b8f542adff2c7c7cdfca6a46844d259bd125d798a3deb1b5bba8bf5c9dde5795520a7a22a0d4033fbcf39ccc9391ce011a2636db656baf0f86c57a3212a57901645a664210a3846223c71326860e59415be2adbd00fb3be73631918657a354d466553a14114ce24a49118eba8e3004b3c7f11e79def4309c2e408f25bbf3397a1da2cb4b911cee985757903cf09e4f4e0d0b69160e55098ae0e8e3b16963e40fa90b9746904173a5eacdb7efbc22e35a4e8f799310c5bdf77db050eb25eb1faa73890264e9b374658ea035fa4b156878265f03352f0acbd15091e1e6881b389a8553f34e9dd279c85b7e29ee1d3abf45f27e7de10730fbadd61951d66ce64ed42caf2b70f877496d717ae6e3c8c38d01d0f863603dc8925646f8008ecbeb401a9528027be08ac35460bdff07d1b76c56b82ee56f0786d371de138ebdf34b94ee9a5ee78e560a21dc5df39351063eb47f6228adcb26ead6aeadf8081430bc232b8ced370bfc58ee8a488cec2721bd47834d11b49b405f304722c5fa0b0b3fc345b89d145c01c8b01033b5c2b0765c6d8a3fe2b459cc2adcdb46545761e6c9e75c50a029afee024535f5400b459c5f36595f0fb690f1d2cae503143a28881b91d51d1a069b1937a208aaa4ee4addae4602de34d2f50f8f2571efab3bcf5ee20aafdf9adf0e5872b4dacc94ff82b94b00ec71e465445de435f1b2815a44fe033635cdd514394511220d922d1627d414c1c7832b10c916751a5e6185b323c82107a500cac418e4dae3ae15d4bfe06e64814fe227c865a6081671d6810ae49093f0a0e1bdedcd1ae6044776b62f09b8a421ec907abb5b71a5bee9d14c9bc17402d04ebe3b7b3670fc54d145b1d0cdfb2c290e3e87ce9eddd8a0fdaef6699f5f1743d3270fe3a35bc41234736f45e7fa30caafa4cc769e34cb15a5dc6cbf4a9b47a3cfbdf2f5a5044a8136b54b48cb89dab3bc4ab932cefecfd3cb5d115009a7362b0af947a8664b73679c47669ba44f7eed835b36191c766d06b77c42f1f829b1948c0d4963800c4a7c0f0e64d79bf1a752a4866ea0fc82b3033e1a5673296e8d7c340988be761893e40e9f38b9aadf6e9999dc9663045895d7c4adae433951f9ca0f7cebe821c15c7fa9c61ef647c5260dbd005915e154a7fa9873c94d9eb65ef919937d48b5db78510a8ec9c29c020c404cc48ea9e418955fb00cf4bf3def971612e47cf363f03fb22d5e9b7ef223474e781b82ed1c1f1c42953aa007e460bd3e7e78d2cccaa3396d252c31b8856a907946371840bd6fc1261fdd20c4546879f79e7924c3ceccd1272a5f0b5b0fb2dd58b04dc49da0b48e5ae0f0c2ff1b3cff6ab4a9bd3d2c0ddecb052625bb75209e5ce23499dfa90c7c47b7c47aec675886a96031b748bd61d58c0994a2488fea4840d18494ac384bdcb8a813e292b4186e5c24302d87054b04773fc1707a7391fc5e61fe03d15a0bb00b82d3ec665d7621555f5a6e0bf5ecb19705ff0d6c823f8811bb3cc5ecd0d043109eb31f7e26e15350b17b2dc8fc6441af6d61b235dd08afdd60e56528f0f84a46a31a29106a8652765bcd3376e6dc27fe260004bd5f6bf4ba1589d710172630a90e9551c8406592f30433e57c1c79a8d561544af2c1619f5b8f87613d39ac5e5d76254947c1d326828a06ec81ff16eeae3976f000178cf5329c75ca31e7feb70d31cbb3325768ab3ba9a11926e40d0b6ff6b538b0faf516c8ff7af2944bee551f1891c3356f105b434726ca6ed19e488b7f61bb623b6257fbee25510d90b0b32d0a7dc4ade2e35e4d99915eb6e2ea4ba5cf4b14e17b14d778d4079468fb4fc839c00801abce2b0a6fda1370d86e66ca2f3280d36fae3a3c4753a83035e1c57c105c4bc864b1ba84ba83928811ca6b49826d73784f748524fa167c68f4e96f3e3734d4e5afb14647b49f4c88c5c9a992e4057f8b00c5ac16e0ce51d3a1c5a17b008753ca77120c385563a9da7c443d70f03b46b71c750c87a2c485ea332b91357a8071dfe06d37ff4223d197ea0abfcd2d12888c58cdbd452849a1a60a54298b4d9e2117c7b857845693c8a34e7824c1614acd30cd6b30c8adee85e3129e0aa57bb06aff1af1c4b87f0ed5dd7e76715e15e2cff053fc02f35c980b70c5d361a53e336f9598f1a87978e442bc2f657cea548da0bd1060d58979bf5e85d8f07daa42d28546fe31bf1c5e35ac418f89ca0b01785f43bfa33be7b69332959e1c294dd14698da553aabdecbc4af7b8ba523fdecfe0b42ddcb07baa39759db45753dd072edfad9fa4f2acd942c1c3e835efee2cbac1113f9f64ecc738499519ae3f3f3a6183bf37be38a5c16e7b373ce56032080ea6e8a632b836c65e95942e8d954861919c2d029475178938ae26cb066fd837559fa4d0a26fc3c785f10d3a3e13a62408e546c798c48e86cc3a719801175822baba91dd8cfcca2961cdec354c53087c649bd5e4ddf8312108392af56bc7c2b45b56f312c7167452db2066971a81fc8ace0d1b72397f129f48f594d69e0d44c9239e88b4afcc361af56d5a8d9ab71b1b35860005ef489b4cebd72d9565af0c3018d00cb5949d9ff62da9fa26d68260c3d1a2346c93bc6844e3e6ef310fcdbb4f39a6be098b9dbf16b1b7c62b41b18679f8ca847dc3e69fc96ee599edfd060796bcf2f0cdd98b05c1bc484d22a0683aa877902260f8a333f8af5043c943482f8a7734902700ea059350e4dab8c3d357c51820211c84017207354286c7f35cbaf70b4ce2be9a56c6578d2f1f1ebcf0e294373ab0dc6b27d9125de79e5a34582aa384c89bcef33b52a83044254cc370047028730c23da6a7846189bceb454a1f27a4c5f1da72cce8a0e53f8194c4456f8fb1b9931d17a460ce6180610b1cd8aa6e28f14a05abdcaa52c22f6f0b86920e4d251307375a042cfadbe47b09ecf73dc38bb6d4134bbf0f9515a249098b8292ffb1b8a0b22b11a98c2bc08b7c9a667ebdf5ae9203ecf0f5b6490fa91c78e9e429b542cdc2365bf35de2972e6cf6dcc46ed160f3f8b38b98cda045dc04b1cf47c4720d4bfa22c695a5b293c79d23e1ad7b9372dbb09f3630736e442d11aeb07ccc60f2536b0a95ab1c084b104dae6534c79aae42a766146e9a3aad80ec2e785b5d52e0f79e2a436472d50a9f10efbd75921199a42341f55527e879e756e7838b2068c568c8cd53b982567840cbe24226961a60769eedb090d5ed1023612953e61b86af4f82552ac6cca7d4428a6e6a075216204436eedae85c24a442e5860e639b7931486f280a985cc205d01f5e7164623a04c914814d5c374cf67eedab7c618d7d889055cdb634d2d9d4df280a111b1c962cc9b76b56f7fc0c6bd94bd94cd0ce46b978bf746f6ef722a13af5d0e7e81544997f95932010c8de50d9b9b8bca3fced898c25a2c6ea024e583fbd9471eb6962eead801722c1c8d428c08d5d4a60c1e53b3b7ca6ff537ea0d788a05b325e8d87810e0b84f9963b6e26733b311f518d18c848911aa754c30378b856eda6a185b8e2a991fa72cb30b4d0b86379bbe325ea4b0768c547a25896b4dcc8283648de9b688d9f70060f15e13c328858049b6b240e2f4d55400d40173bab8b5d7efeecf67c885e788658d52b19afa7745b80c428b729c95ef510ed84c2b75b242a762a3bad1605e97939fb1b5c2ff0a2205b394acac27be21299c878c165a891395bdc1a738db63b7f4110a1ddfca6617e2e057ec985870711cf5a011f1c3c6f40d2687f9ff9cea570366c313c77addbf4f66583702d90f775d289006ea25b90924964d924d32c8077d07f788f6f203f403fdaf892c69ebc74212e784c5247aac8568d726f9500f7c8d12dcf7fd4c97eade97f642b0e9bde3d4ac95d4bcbfb42f47a3a278d93fdb59dda6ca642b8b7c22169c6aa994124378f8c7ba2c131b687e15ddc82e017826b8862b16f4f80e63ed0e0a52f4f6099b8ea7c2d1f4659d4a6c37b7b18dc8c6608eeb2bb522f13af4577c0675685b72f1ffa58e288ed4a4f97f6b426a99d8da0a90441bf00cdc5de4afbb2ba5ff74a74fbc5b521c028fbaddd23ac72f4e8f23a546a115c4192885bd2cf7c5bdd1b84a7e4ffc3eddebf4fbaa32a46ff22348a1ea4732c7971efcf03a254d7cd2679ca63b26728b7ffc8fd926fb0942dd27e54697e7b71d113111109122e6a2719d1bacf8d9ab035a94eb32a22adae53811c53d88eaa0adb673f3eb11ee920453af23851e0e0f4208365d473bea9129cbdee9f0dad467feca463309525f025eb5b6be3ec98ceddcfc9778f5d3b8d39da0dfae4397fd0a7e5cb3452ca38002528d64072721d8298fffc5e07baa1a6adb00aae9cb5af3d9ceab362de855868aa8a71bad2593ef7c86046fcd65391cb092fcc1095d016f5f2263f903ac4034b0ed96bcb2e2718995f9d269f0603f39f614538df5884d12576cbf048d87578afa11b2b2a6dcb34293292708af1fef472edf9e2accd5747df0e2556758eaf08198e6b5293b33e35b13582daaa518e0cbf226f258023115369746670eccb70ca59e59ac4b5451812e801e7e9153a12836596471f3bdb421ba85d577516df82640bfaf8c71a07f9dc5c499e435022021f60af229b55c58c7cfe69ecfecbcc4b2bad66d1c257e52ccda90a8d9ba1b8188d609481a9e4b81e89ffad127c070d26d732e77699c31768bc24961c2286d9803827a8f10af6ffd988bc3a7326c0baf9d903094a4ec72d09c02151379af2f1816c330410fb9de198ac6f3699fb36d6efa66ebeeb449baa50b0528165031c85d3b596570acce73a5cfa283b0391c34b1be148cbaab030f3a1318e9d5366e86f778f5cec15871e60f807035c0a27d67c7b6ee82f56343e831db22e06cda3bc38eb3d5640950ee4badfe14e65b833bc1483486e915574949133cd529479615a19a05a49c8329b61c5156f5fa4940c0ce5e355a976662fdd9c15a80afbdd0d58e789c9ef105cddd7c89d0ede82a7a76bcebb5417d123256fe677295654cde2e9b5220600fc04ec975617c5df3fe5308336060d007267d346ad3f93b55fc7599400d87350180552fe031c33cd3db981d3321f4ef6c12551b8f276fd9a6afd00c81ffe792de545f5cc446a873c3ae790a1d7e8afa187a4b928b5ddc88ed49f4902f8342b5e6d3ad4c4eadb689fe22958957e05db0b851cd0572071f79e5e4b5181f512bdf552b167f6794af89d40a7d24791264344419b4c2943322cb7268e5b15d34d00ff02a7202f272445f034be576d69340e05dbe57a89b15539ed258a3c7076dfaebb17601628c38263376fa37a1cfa67fa1a03f2b5463125c02bb9993102edfe3f57426fc18cb9e262ee4904a034ef95426af16c9cb0cacdb252763e164a3352201372755c9c9d2df8325ac5e668c6aec43bfbbf334e491a25cafd03ff401f01084e944a40469909eb4138ffada792ea8ff48d328ede9d9446d671d9c7f40b6264cda36b0a5523516f7bcd1752cad37543693e0b99a78aa92ccf1f285876caeb5e05565e5447001ee681398b79474a205169bdf73a573749407239de81809991101dc8af8664712bdaf2c59bccbdff9ae2cf418ab2ea4d8e6056097532cebcac4b80c17e1f3cf00aaf39b86e0313907ae731e3c576ca90b744b0360ac9952731927c5c527e55ee7091112e26b067c3604b436e43d2f32b35761a306107b602d68f238e1c464633dc8dd415f8ad034889731bf6cd7300514d946dd01ed0abaa79e07409bac51a45116895bcd3818226e52a3a0aaa78afa470c6f451707f94ecfd0be36c8d9795ccb100414ebba554002d232e3041fe944c5768b04edfdde218046e4b48ab287c2e9c7a47ffbbb1b6155d73d80841b4c8c8ec173b8f5094a7dc89e3a288b567b69f83670da24835b9433e24dd93c7ffdbaebe72fb953ee9a7ed621c0d88a1633fa3b79f9552e6fc7c84c97a3ccf5d0cd782ade2e6bd1651ce0075efdd2716d2aa03d021b877d473e39d2f54c6c76f704ef7c62a584cdd92ffbbc6bfff5767e0a991fe740943f5c14e43b7fd16b808e3ee20baac32baa4dbdfa09f444438e36cd0b4b29c9b56341fcdb3eb911146fad99c20aa817274b8008eb8965a0ec72b1471f459a5b808d7e66444b2bfabd5c8b185e7ac46e098f9106efcbf3fd065624f1de4eadfc97081a58ccce0ef79802388773dfa12ca45d5cfdef5551e943a3ccbcc16bc1bf38f052590c0693bcaa979af64d88b770cfc8a8f3f74982f71f623c9c8012352b441f74532c469c12a842916e6ba7613bde125a515d9901bbf3a213b64c57c002a61056358f734512f2e091742cc3c89cd0c886d77a3e52b29bb8d66d97d3027ec8f84e0ea708b212f3038be5a20d080b5918afdb4226841ef51f708cde1b18eb8dbe77e53ce2055a0d433efb6603eba3bbcc268ad395ea70105078f18fd3d1b27f8d729a62df7620a2e8e3042ad728d40064f4ead8356489ab6160910b9644c83b683d72c742a43e87324e3e1f373e46f0bace32edca288b5c711071bb7e4211579dc393e816988bbc4a311db6c430ef2681fac465e967288e0aa6f6701c80e4a8683cc1c06f4766e8b0d6513ffb9ccc7b77cd85fdddd8c837a8cb3475319ecb28113be999cd1fe2fdbaf1e277cd6e97136e47fbc2ceacb07a6ffee00ef6cbd199116c3e1998452ec481a268684fc8e13e53218fe4c775180c1689a68a2bd52c17276c25b192827fe5de147f6f38d8d508c6cc7613d7b2d7605e43a511a113a5e10731731355e101aed88d609c69b46a025c9b5470ce54cf7b3fff03c567554e13831db14b0abb7126ca08d4d7a1363c38a0de8daa047ef868c97d5d54d8a1556b2204a07e4385f1a61ec3be95051b47fa27e0c7e7b9e8a2f9947f654728301d2cafc153a42f40d447c4bb32f7bf427753a7159d3d976beae8ba1e55ebdaf8fa5d2ad0b3c0edaf57b4d7df8abdb169e2351c45a6d7e041b0769f2a85e92e90f7023e2a781eb4e5fc561f21da524c725dbc32f85f27b2aefe18d03f2bb412937735a9213008027fef1c57d4aa28777d0e88523e6bade6bd60c7cd1a811095b299426ab6fb6e5ae1025bd0e29c5ca4420e9abb88c4066fdbb67bec39728c5b8153015d8082298932f869aada4c02e854ea797053e12a80b455e124b97a86e6daf8af1e4bf386aeee8bd8f4abb33e23345db790e80d2c37f3ade0cf4fd30d65f6d7e7410dfad26348e845e38ed70aba4a7e151dd3a9599c21776b2f53db5fda2e794851d5aecb1b0949040301681a7f262ffddd55b397605b67724573cb2ab4e094a30f3a0a69cb8fa882a5d016fbf81c982a6e6e20e65198f5f2a72e5343905ab10e024a1372d15f93dae8e21123343ce899e5ddd96256f404156227c13692b2ed452dff2455dfdf9a7dda9cec88355183eb8af044e7996dfa1a0d6b5eb1b9a24ce80feb921696061409081cb0704bd9ae12f08f5f87bbd316dec5519d03d98a326e9276b4bab6e52c7f6448607a51402de76bf847e7e76389d9057d83f39da279603f97d6176adb922bb26a7fbc4f6f44fbd50210478e81d2ead063e775c7099d195de18a731300f997f9e76413d8bd8c11f9d678eefa91030d838eb992f817159a4d1f382a0285876a3a8945fbb75bd55f23ab18beda950fd0cfd4b54815814fffe63e348b73a3622ae8724b5117de1b64537cc6d31e2818ec7852b3db34de596f49e532db9452fa077c57bd2e8cfff15028432fdfbe7c9552aabfa0748adfdb538d897ddeb047cfcf6c7c09642c76a3aa747064de484c11f7b22b1293afead713ab3113801d7063001b056838572bce10f69bb1137e70f6c060d1b79f9d27eba5f7a6fa3c660752133e73d1728875523d962f7b0f4034f46aa03f33bc6330b79def10a6836e31c8e73a691f5577c85f7adc86efab475964df74b98051a2fb9be3456109e026a2f3644f2e9ed3e15b613d4fd092684b78b386f930e01f0ba87f2491257fb9c762afb20c6d8cc4157eac6f43e2ce2ace09ea257eea3a651791793c3c72c98a61e8d82d064cd3b605621dbcbcb8ce60ff823ee0bef46dafbb6f30efca89903711f41205f36a4880dc20278a6b6c40bc62da316c369ce76851484cd81d7541ff031b00c5336721b0b5fd250354a65d15594e75ab7a499d9e917ff87fad7c63b069d2ccd275acf59e40a40d73b97e868b1e499b9299d2e527274a785d6776128c69c06f41bbf34fade3572f92a05281ecdd17eb2d06ed0ee0beb529b3f5cedb92d3e58e12f608782356a0f0287a2bf5ad0199b21d5e23e734a2bf04d4f52c75079c94a5159908b54d7c1fc61bae2864661b203c0a0458c65c37c662aed04304da3d2bad8b5c5bd336e9fb797eb0c6b5a8e64cf3c763c64b7a62dc847a6c5405d96e22c70dbda5f48bf9296420bab57e685abf9d2ce1d91dfe7bc574bb5673cd1b6dec2af630c63988761d7a4864e10c59874575b6756b2e0051381f998743aae03163eee062cb3bca156ff8137813d6a6db84b1dbea0823c02834be6fd83fb0d9e9dad7eb1653ae10a1f6617bf9f766c6a1dd0005fcc2f7ef659166856f37631dd9980bac323ea608deb1eebe58d38f02b6b784dc3efca4c399ae6c5aece7abe46cbec9c6bf90ed40091c2676ef4bf74bbbb88d1d243d0ea32d7e3642df1e4af47194119dbe3418d89aa562573ad02ce5b8d2ef68d79b2f9c3c5f52b6c1974e486fd094471c333a92ab3466821c08cc19a775fa5a5394cb955149e5ca71feca4b51c787c43cc9fb01b540360012f089464e53646bf38840915dff84b7c0b03f6c379b40461aebdbf01e06e90c04a2315446b96d17cb03e39deda7f68cfc8790e3f15d7ff0d65dd858a36c9b35954e7210cb38a46becb46af21b76f0871cd9417b1c7992c8feb108130b5bbb3a4eddc1a605b2ae504a6dc93a2f551f77cde9ace40466f37d97cac72a79f570b2fe288d564b9a8bab0220a179aa2b6ab3de0911559967f5ddd0f9b28e73773f263dab06a5aef12e570ac52920ba9274f69b211e92edddbe4bc0f6a34e8cfc8a6d8d851ad29647a21aab5e91b00f252eb1080009e101bbb568727c62417beb4dfca32cb60b7447818aeb9fc66cbc770287b405ddd7f3f65cc3c4bbd4586664d1f0f4e06c2965a8d815027a9b26dc7b99a38b6285283182f3092799f370b41588f27a9805b7039b71e5863d93dbd199a4f9c043871fed019ebab7b041612445f1ee47c2823000c5d1984f89627b7a20252949e8668186311d38c3f0c4f6861950caf7c4b377c1e201554152d95fc707b0b19b36af8d7bcdb799d3ed5c10291766724ea81f00a187149647d0175d6971ae0ede5769246988be811ba3e89a613e297074098d6b598d036a6781005a403bccb2763d4181f7ba8dd314c920764f3a0eb8ef7118013f7b9e44198dea4e16977b80b9ab9940a7313414814d71bf83476fa1b61f30fbe663df12b3312915de1bd993861f6e43e8d63e607351e843ff449833f9034c3faac6ff32ec6d442d5749c7d29c00b3b29d757a68f5ac81d8a71bf45b9ba8b0382bb35beec60b36ac963dc246c909e287a62b1d5f3a1c01205bd4e2369abdb39ed5350e3f284981266a507b032317f32444fd78704f22b0ddfa349fcd7b0d107e7bfdcec110857a3bfa44029d152cf29838700e73c9edfdb60a044188ef0d973a3f7cf38c6a97597203680000 := by decide +kernel

end A279609Product

namespace A279609Trace

open A279609Certificate OMA.S_oeis_a279609

def endpoint : ℕ := 2 * A279609Product.multipliers.prod

theorem endpoint_ge : (2 : ℕ) ^ 94623 ≤ endpoint := by
  unfold endpoint
  rw [A279609Product.terminal_product, ← Nat.one_shiftLeft 94623]
  decide +kernel

theorem endpoint_pos : 0 < endpoint :=
  (pow_pos (by decide : 0 < (2 : ℕ)) 94623).trans_le endpoint_ge

theorem endpoint_cutoff : (65588 : ℝ) < Real.log (2 * (endpoint : ℝ)) := by
  have hpow : (2:ℝ)^94623 ≤ (endpoint:ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).2 endpoint_ge
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2^94623) hpow
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  rw [Real.log_mul (by norm_num) (by exact_mod_cast endpoint_pos.ne')]
  linarith only [hlog, Real.log_two_gt_d9]

/-- Each multiplier wins the prime comparison at the current state, and taking
that step preserves the required inequality on F. -/
def Steps (u : ℕ) : List ℕ → Prop
  | [] => True
  | p :: ps => Best u p ∧ F u ≤ F (u * p) ∧ Steps (u * p) ps

theorem prefix_of_steps (u : ℕ) (ps : List ℕ) (h : Steps u ps) :
    Prefix u (u * ps.prod) := by
  induction ps generalizing u with
  | nil => simpa only [List.prod_nil, Nat.mul_one] using Prefix.last u
  | cons p ps ih =>
    obtain ⟨best, gap, rest⟩ := h
    simpa only [List.prod_cons, ← Nat.mul_assoc] using
      Prefix.step best gap (ih (u * p) rest)

theorem h1_of_steps (h : Steps 2 A279609Product.multipliers) : OMA.R_oeis_a279609_R1.H1 :=
  finite_prefix_suffices endpoint_pos (prefix_of_steps 2 A279609Product.multipliers h) endpoint_cutoff

end A279609Trace

namespace A279609Certificate
open Real CA279609 OMA.S_oeis_a279609
open ArithmeticFunction (sigma)

/-- A uniform bound on all first or later transitions for primes beyond T. -/
theorem rate_beyond {T q : ℕ} (hT : 1 < T) (hq : q.Prime) (hlt : T < q) (a : ℕ) :
    rate q a < log (1 + 1/(T:ℝ)) / log T := by
  apply lt_of_le_of_lt (rate_antitone hq (Nat.zero_le a))
  rw [rate_formula hq]
  simp only [pow_zero, ArithmeticFunction.sigma_one, Nat.cast_one, mul_one]
  have ht : 0 < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hqt : (T:ℝ) < q := by exact_mod_cast hlt
  have hq0 := ht.trans hqt
  have hlog : 0 < log T := log_pos (by exact_mod_cast hT)
  have hlog' := log_lt_log ht hqt
  have htop := log_lt_log (by positivity : (0:ℝ) < 1+1/(q:ℝ))
    (show 1+1/(q:ℝ) < 1+1/(T:ℝ) by linarith [one_div_lt_one_div_of_lt ht hqt])
  exact (div_lt_div_of_pos_right htop (hlog.trans hlog')).trans_le
    (div_le_div_of_nonneg_left (log_nonneg (by have := one_div_pos.mpr ht; linarith)) hlog hlog'.le)

theorem best_of_finite_comparisons {T u p : ℕ} (hT : 1 < T) (hp : p.Prime)
    (hcut : log (1 + 1/(T:ℝ)) / log T ≤ rate p (u.factorization p))
    (hfinite : ∀ q ∈ Nat.primesLE T, q ≠ p → rate q (u.factorization q) < rate p (u.factorization p)) :
    Best u p := by
  refine ⟨hp,fun q hq hne => ?_⟩
  by_cases h : q ≤ T
  · exact hfinite q (Nat.mem_primesLE.mpr ⟨h,hq⟩) hne
  · exact (rate_beyond hT hq (by omega) _).trans_le hcut

noncomputable def realGap (n : ℕ) : ℝ :=
  let h : ℝ := harmonic n
  h + exp h * log h - (sigma 1 n : ℝ)

noncomputable def normalizedGap (n : ℕ) : ℝ := realGap n / n

theorem floor_realGap (n : ℕ) : F n = ⌊realGap n⌋ := by
  unfold F realGap
  rw [Int.floor_sub_natCast]

theorem step_of_normalized_gap {u p : ℕ} (hu : 0 < u) (hp : 0 < p)
    (h : normalizedGap u / p ≤ normalizedGap (u*p)) : F u ≤ F (u*p) := by
  rw [floor_realGap, floor_realGap]
  apply Int.floor_mono
  unfold normalizedGap at h
  rw [div_div, Nat.cast_mul] at h
  exact (div_le_div_iff_of_pos_right (by positivity)).mp h

end A279609Certificate

namespace A279609Certificate
open Real Finset OMA.S_oeis_a279609
open ArithmeticFunction (sigma)

theorem gamma_between_harmonics {n : ℕ} (hn : 0 < n) :
    (harmonic n : ℝ) - log (n+1:ℝ) ≤ eulerMascheroniConstant ∧
      eulerMascheroniConstant ≤ (harmonic n : ℝ) - log n := by
  constructor
  · exact (eulerMascheroniSeq_lt_eulerMascheroniConstant n).le
  · simpa [eulerMascheroniSeq',hn.ne'] using (eulerMascheroniConstant_lt_eulerMascheroniSeq' n).le

theorem offset_bounds {n : ℕ} (hn : 0 < n) :
    eulerMascheroniConstant ≤ (harmonic n : ℝ) - log n ∧
      (harmonic n : ℝ) - log n ≤ eulerMascheroniConstant + 1/(n:ℝ) := by
  obtain ⟨hl,hh⟩ := gamma_between_harmonics hn
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [log_div (by positivity) hpos.ne',add_div,div_self hpos.ne'] at hr
  exact ⟨hh,by linarith⟩

theorem normalized_formula {n : ℕ} (hn : 0 < n) :
    normalizedGap n = (harmonic n : ℝ)/n +
      exp ((harmonic n : ℝ)-log n)*log (harmonic n:ℝ) - (sigma 1 n : ℝ)/n := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold normalizedGap realGap
  rw [exp_sub,exp_log hpos]
  ring

/-- One outward rounding unit covers the analytic tail used by the integer log checker. -/
theorem log_tail_40 {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    let s := 2 * ∑ j ∈ range 40, z^(2*j+1) / (2*(j:ℝ)+1)
    s ≤ log ((1+z)/(1-z)) ∧ log ((1+z)/(1-z)) ≤ s + 1/2^96 := by
  let s := ∑ j ∈ range 40, z^(2*j+1) / (2*(j:ℝ)+1)
  have h1 : z < 1 := by linarith
  have hl : s ≤ _ := sum_range_le_log_div hz h1 40
  have hu := log_div_le_sum_range_add hz h1 40
  change (1/2:ℝ)*log ((1+z)/(1-z)) ≤ s + z^81/(1-z^2) at hu
  have hzsq : z^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hz hz' 2
  have htail : z^81/(1-z^2) ≤ (1/3:ℝ)^81 / (1-(1/3)^2) :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ hz hz' 81) (by norm_num) (by linarith)
  have hnum : 2*((1/3:ℝ)^81/(1-(1/3)^2)) ≤ 1/2^96 := by norm_num
  change 2*s ≤ _ ∧ _ ≤ 2*s + _
  constructor <;> linarith

theorem exp_tail_32 {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    let s := ∑ j ∈ range 33, z^j / Nat.factorial j
    s ≤ exp z ∧ exp z ≤ s+1/2^96 := by
  refine ⟨sum_le_exp_of_nonneg hz 33, ?_⟩
  have h := Real.exp_bound' hz hz' (show 0 < 33 by decide)
  have hzpow : z^33 ≤ 1 := by simpa using pow_le_pow_left₀ hz hz' 33
  have ht : z^33 * (33+1) / ((33).factorial * (33:ℝ)) ≤ 1/2^96 := by
    norm_num [Nat.factorial] at *
    linarith
  linarith

private noncomputable def expPoly (x : ℝ) := ∑ j ∈ range 6, (x/4)^j / Nat.factorial j
private noncomputable def logPoly (z : ℝ) := 2*∑ j ∈ range 4, z^(2*j+1)/(2*(j:ℝ)+1)

/-- Small exact floor values are certified by rational polynomial inequalities. -/
private theorem floor_from_polynomials {x : ℝ} {k : ℤ} (hx : 1 ≤ x) (hx4 : x ≤ 4)
    (hl : (k:ℝ) ≤ x + (expPoly x)^4 * logPoly ((x-1)/(x+1)))
    (hu : x + (expPoly x + (x/4)^6*7/(720*6))^4 *
        (logPoly ((x-1)/(x+1)) + 2*((x-1)/(x+1))^9/(1-((x-1)/(x+1))^2)) < (k:ℝ)+1) :
    ⌊x + exp x * log x⌋ = k := by
  let z := (x-1)/(x+1)
  have hx0 : 0 < x+1 := by linarith
  have hz0 : 0 ≤ z := div_nonneg (by linarith) hx0.le
  have hz1 : z < 1 := (div_lt_one hx0).mpr (by linarith)
  have hid : (1+z)/(1-z)=x := by
    apply (div_eq_iff (by linarith : 1-z≠0)).mpr
    dsimp [z]; field_simp; ring
  have hlog := sum_range_le_log_div hz0 hz1 4
  have hlog' := log_div_le_sum_range_add hz0 hz1 4
  rw [hid] at hlog hlog'
  change (1/2:ℝ)*log x ≤ _ + z^9/(1-z^2) at hlog'
  have hll : logPoly z ≤ log x := by unfold logPoly; linarith
  have hlu : log x ≤ logPoly z + 2*z^9/(1-z^2) := by
    rw [mul_div_assoc]; unfold logPoly; linarith only [hlog']
  have hp0 : 0 ≤ expPoly x := by unfold expPoly; positivity
  have hq0 : 0 ≤ logPoly z := by unfold logPoly; positivity
  have hle : expPoly x ≤ exp (x/4) := sum_le_exp_of_nonneg (by linarith) 6
  have hge := Real.exp_bound' (x := x/4) (by linarith) (by linarith) (show 0<6 by decide)
  have hge' : exp (x/4) ≤ expPoly x + (x/4)^6*7/(720*6) := by
    unfold expPoly; convert hge using 1; norm_num [Nat.factorial]
  have hre : exp x = exp (x/4)^4 := by rw [←exp_nat_mul]; congr 1; norm_num; ring
  rw [Int.floor_eq_iff,hre]
  constructor
  · exact hl.trans (add_le_add_right (mul_le_mul (pow_le_pow_left₀ hp0 hle 4) hll hq0 (by positivity)) x)
  · apply lt_of_le_of_lt _ hu
    apply add_le_add_right
    exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le hge' 4) hlu (log_nonneg hx) (by positivity)

/-- The only transition in the finite run where the real gap decreases. -/
theorem exceptional_floors : F 6 = 0 ∧ F 12 = 0 := by
  have h6 : (harmonic 6 : ℝ) = 49/20 := by norm_num
  have h12 : (harmonic 12 : ℝ) = 86021/27720 := by norm_num
  have f6 := floor_from_polynomials (x := 49/20) (k := 12) (by norm_num) (by norm_num)
    (by norm_num [expPoly,logPoly,sum_range_succ,Nat.factorial])
    (by norm_num [expPoly,logPoly,sum_range_succ,Nat.factorial])
  have f12 := floor_from_polynomials (x := 86021/27720) (k := 28) (by norm_num) (by norm_num)
    (by norm_num [expPoly,logPoly,sum_range_succ,Nat.factorial])
    (by norm_num [expPoly,logPoly,sum_range_succ,Nat.factorial])
  have s6 : sigma 1 6 = 12 := by decide
  have s12 : sigma 1 12 = 28 := by decide
  simp only [F,h6,h12,f6,f12,s6,s12]; decide

end A279609Certificate

namespace A279609StepProof

open A279609Certificate A279609Product OMA.S_oeis_a279609

private def smallPrimeOK (p : ℕ) : Bool :=
  if p ≤ 16 then decide (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13)
  else if p ≤ 256 then decide (p.Coprime 20922789888000) else true

private def largeFactors : List ℕ := multipliers.filter (fun p => decide (256 < p))

private theorem small_checks : multipliers.all smallPrimeOK = true := by decide +kernel

private theorem size_checks : multipliers.all (fun p => decide (p ≤ 65536)) = true := by
  decide +kernel

private theorem large_coprime : largeFactors.prod.Coprime (Nat.factorial 256) := by
  decide +kernel

private theorem prime_of_bounded_coprime {p b : ℕ} (hp : 2 ≤ p) (hs : p.sqrt ≤ b)
    (hc : p.Coprime (Nat.factorial b)) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro d hd hd' hdiv
  have h := Nat.eq_one_of_dvd_coprimes hc hdiv (Nat.dvd_factorial (by omega) (hd'.trans hs))
  omega

/-- Each of the 6,663 multipliers is prime. A composite at most 65,536 has
a divisor between 2 and 256. Every such divisor divides 256 factorial. -/
theorem trace_primes {p : ℕ} (hp : p ∈ multipliers) : p.Prime := by
  by_cases hs : p ≤ 256
  · have h := (List.all_eq_true.mp small_checks) p hp
    by_cases ht : p ≤ 16
    · simp only [smallPrimeOK, if_pos ht, decide_eq_true_eq] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · simp only [smallPrimeOK, if_neg ht, if_pos hs, decide_eq_true_eq] at h
      apply prime_of_bounded_coprime (b := 16) (by omega) ((Nat.sqrt_le_sqrt hs).trans (Nat.sqrt_eq 16).le)
      simpa only [show Nat.factorial 16 = 20922789888000 by decide] using h
  · have hbound : p ≤ 65536 := of_decide_eq_true ((List.all_eq_true.mp size_checks) p hp)
    have hlarge : p ∈ largeFactors := List.mem_filter.mpr ⟨hp, by simp [lt_of_not_ge hs]⟩
    have hcop := large_coprime.coprime_dvd_left (List.dvd_prod hlarge)
    exact prime_of_bounded_coprime (by omega) ((Nat.sqrt_le_sqrt hbound).trans (Nat.sqrt_eq 256).le) hcop

noncomputable abbrev nextRate (u p : ℕ) : ℝ := rate p (u.factorization p)

/-- Above the terminal state check all remaining rates once. At preceding
states only compare the chosen rate with the previous chosen rate. -/
def Ordered (u : ℕ) (ceiling : ℝ) : List ℕ → Prop
  | [] => ∀ q : ℕ, q.Prime → nextRate u q < ceiling
  | p :: ps => nextRate u p < ceiling ∧ Ordered (u * p) (nextRate u p) ps

/-- A nonnegative normalized margin, or the exceptional equal floors. -/
def GapTests (u : ℕ) : List ℕ → Prop
  | [] => True
  | p :: ps =>
    (normalizedGap u / (p : ℝ) ≤ normalizedGap (u * p) ∨ (u = 6 ∧ p = 2)) ∧
      GapTests (u * p) ps

theorem other_rate {u p q : ℕ} (hu : 0 < u) (hp : p.Prime) (hq : q ≠ p) :
    nextRate (u * p) q = nextRate u q := by
  unfold nextRate
  rw [Nat.factorization_mul hu.ne' hp.ne_zero, Finsupp.add_apply, hp.factorization]
  simp [Ne.symm hq]

theorem steps_of_checks (ps : List ℕ) {u : ℕ} {ceiling : ℝ} (hu : 0 < u)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hs : Ordered u ceiling ps) (hg : GapTests u ps) :
    (∀ q : ℕ, q.Prime → nextRate u q < ceiling) ∧ A279609Trace.Steps u ps := by
  induction ps generalizing u ceiling with
  | nil => exact ⟨hs, trivial⟩
  | cons p ps ih =>
    obtain ⟨hselected, horder⟩ := hs
    obtain ⟨hgap, hrest⟩ := hg
    have hprime := hp p List.mem_cons_self
    obtain ⟨hbound, hsteps⟩ := ih (Nat.mul_pos hu hprime.pos)
      (fun q hq => hp q (List.mem_cons_of_mem _ hq)) horder hrest
    have hbest : Best u p := ⟨hprime, fun q hq hne => by
      simpa only [other_rate hu hprime hne] using hbound q hq⟩
    refine ⟨fun q hq => ?_, hbest, ?_, hsteps⟩
    · by_cases heq : q = p
      · simpa only [heq] using hselected
      · exact (hbest.2 q hq heq).trans hselected
    · rcases hgap with h | ⟨rfl, rfl⟩
      · exact step_of_normalized_gap hu hprime.pos h
      · exact exceptional_floors.1.le.trans exceptional_floors.2.ge

theorem h1_of_ordered_and_gaps (horder : Ordered 2 1 multipliers)
    (hgap : GapTests 2 multipliers) : OMA.R_oeis_a279609_R1.H1 :=
  A279609Trace.h1_of_steps ((steps_of_checks multipliers (by decide) (fun _ h => trace_primes h)
    horder hgap).2)

end A279609StepProof

namespace A279609Terminal

open A279609Trace A279609StepProof A279609Certificate Real
open ArithmeticFunction (sigma sigma_one_apply_prime_pow)

private def every (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, b => f b
  | d + 1, b => every f d b && every f d (b + 2 ^ d)

private theorem of_every {f : ℕ → Bool} (d b : ℕ) (h : every f d b = true)
    (q : ℕ) (hl : b ≤ q) (hu : q < b + 2 ^ d) : f q = true := by
  induction d generalizing b with
  | zero =>
    simp only [pow_zero] at hu
    have heq : q = b := by omega
    subst q
    exact h
  | succ d ih =>
    obtain ⟨hleft, hright⟩ := Bool.and_eq_true_iff.mp h
    by_cases hmid : q < b + 2 ^ d
    · exact ih b hleft hl hmid
    · apply ih (b + 2 ^ d) hright (by omega)
      rw [pow_succ] at hu
      omega

/-- A lower bound for the exponent of every prime q in the terminal product. -/
private def exponentNeeded (q : ℕ) : ℕ :=
  if 353 ≤ q then 1 else if 57 ≤ q then 2 else if 22 ≤ q then 3
  else if 13 ≤ q then 4 else if 9 ≤ q then 5 else if 7 ≤ q then 6
  else if 5 ≤ q then 7 else if 4 ≤ q then 9 else if 3 ≤ q then 11 else 19

private def dividesAt (v q : ℕ) : Bool :=
  if 353 ≤ q then v % q == 0 else if 2 ≤ q then v % (q ^ exponentNeeded q) == 0 else true

private theorem join_blocks {f : ℕ → Bool} {d b : ℕ} (hl : every f d b = true)
    (hr : every f d (b + 2 ^ d) = true) : every f (d+1) b = true :=
  Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private theorem divisions : every (dividesAt endpoint) 16 0 = true := by
  rw [endpoint, A279609Product.terminal_product]
  iterate 5 all_goals apply join_blocks
  all_goals decide +kernel

private theorem power_divides {q : ℕ} (hl : 2 ≤ q) (hu : q < 65536) :
    q ^ exponentNeeded q ∣ endpoint := by
  have h := of_every 16 0 divisions q (Nat.zero_le q) (by simpa using hu)
  by_cases hq : 353 ≤ q
  · simpa [dividesAt, exponentNeeded, hq, Nat.dvd_iff_mod_eq_zero] using h
  · simpa [dividesAt, hq, hl, Nat.dvd_iff_mod_eq_zero] using h

private theorem last_formula : rate 2 18 = log (1 + 1 / 1048574) / log 2 := by
  have hs : sigma 1 (2 ^ 18) = 524287 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    decide +kernel
  rw [rate_formula Nat.prime_two, hs]
  norm_num

/-- Use q ≥ b and q^a ∣ v to bound the next rate at v. Only the two
integer comparisons about b, a and k depend on the band. -/
private theorem band_bound {q b a k : ℕ} (hq : q.Prime) (hb : b ≤ q)
    (hk : 2 ^ k ≤ b ^ 16)
    (hw : 16 * 1048575 < k * (b * ∑ j ∈ Finset.range (a+1), b ^ j))
    (hdvd : q ^ a ∣ endpoint) : nextRate endpoint q < rate 2 18 := by
  let d : ℕ := q * sigma 1 (q ^ a)
  have hs : b * (∑ j ∈ Finset.range (a+1), b ^ j) ≤ d := by
    unfold d
    rw [sigma_one_apply_prime_pow hq]
    exact Nat.mul_le_mul hb (Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left hb j)
  have hw' := hw.trans_le (Nat.mul_le_mul_left k hs)
  have hd : 0 < (d : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (fun h => by simp [h] at hw'))
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hlq : 0 < log (q : ℝ) := log_pos (by exact_mod_cast hq.one_lt)
  have hpow : (2 : ℝ) ^ k ≤ (q : ℝ) ^ 16 := by
    exact_mod_cast hk.trans (Nat.pow_le_pow_left hb 16)
  have hlog := log_le_log (by positivity) hpow
  rw [log_pow, log_pow] at hlog
  norm_num1 at hlog
  have hreal : (16:ℝ) * 1048575 < (k:ℝ) * d := by exact_mod_cast hw'
  have hprod : 1048575 * log 2 < d * log q := by
    calc
      1048575 * log 2 = (16 * 1048575 * log 2) / 16 := by ring
      _ < ((k : ℝ) * d * log 2) / 16 :=
        (div_lt_div_iff_of_pos_right (by norm_num)).mpr (mul_lt_mul_of_pos_right hreal hl2)
      _ = ((k : ℝ) * log 2 * d) / 16 := by ring
      _ ≤ (16 * log q * d) / 16 :=
        (div_le_div_iff_of_pos_right (by norm_num)).mpr (mul_le_mul_of_nonneg_right hlog hd.le)
      _ = d * log q := by ring
  have hlow : (1:ℝ)/1048575 ≤ log (1 + 1/1048574) := by
    convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1+1/1048574) using 1
    norm_num
  have hu : log (1+1/(d:ℝ)) ≤ 1/d := by
    linarith only [log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+1/(d:ℝ))]
  calc
    nextRate endpoint q ≤ rate q a :=
      rate_antitone hq ((hq.pow_dvd_iff_le_factorization endpoint_pos.ne').mp hdvd)
    _ = log (1+1/(d:ℝ))/log q := by rw [rate_formula hq]; simp [d]
    _ ≤ (1/(d:ℝ))/log q := div_le_div_of_nonneg_right hu hlq.le
    _ < (1/1048575)/log 2 := by
      rw [div_div, div_div]
      exact one_div_lt_one_div_of_lt (mul_pos (by norm_num) hl2) hprod
    _ ≤ rate 2 18 := by rw [last_formula]; exact div_le_div_of_nonneg_right hlow hl2.le

theorem terminal_rates {q : ℕ} (hq : q.Prime) : nextRate endpoint q < rate 2 18 := by
  by_cases h : 65536 ≤ q
  · exact band_bound (a := 0) (k := 256) hq h (by decide +kernel) (by decide +kernel) (by simp)
  have hdvd := power_divides hq.two_le (Nat.lt_of_not_ge h)
  by_cases h353 : 353 ≤ q
  · exact band_bound (a := 1) (k := 135) hq h353 (by decide +kernel) (by decide +kernel)
      (by simpa [exponentNeeded, h353] using hdvd)
  by_cases h57 : 57 ≤ q
  · exact band_bound (a := 2) (k := 93) hq h57 (by decide +kernel) (by decide +kernel)
      (by simpa [exponentNeeded, h353, h57] using hdvd)
  by_cases h22 : 22 ≤ q
  · exact band_bound (a := 3) (k := 71) hq h22 (by decide +kernel) (by decide +kernel)
      (by simpa [exponentNeeded, h353, h57, h22] using hdvd)
  by_cases h13 : 13 ≤ q
  · exact band_bound (a := 4) (k := 59) hq h13 (by decide +kernel) (by decide +kernel)
      (by simpa [exponentNeeded, h353, h57, h22, h13] using hdvd)
  by_cases h9 : 9 ≤ q
  · exact band_bound (a := 5) (k := 50) hq h9 (by decide +kernel) (by decide +kernel)
      (by simpa [exponentNeeded, h353, h57, h22, h13, h9] using hdvd)
  by_cases h7 : 7 ≤ q
  · exact band_bound (a := 6) (k := 44) hq h7 (by decide +kernel) (by decide +kernel)
      (by simpa [exponentNeeded, h353, h57, h22, h13, h9, h7] using hdvd)
  by_cases h5 : 5 ≤ q
  · exact band_bound (a := 7) (k := 37) hq h5 (by decide +kernel) (by decide +kernel)
      (by simpa [exponentNeeded, h353, h57, h22, h13, h9, h7, h5] using hdvd)
  by_cases h4 : 4 ≤ q
  · exact band_bound (a := 9) (k := 32) hq h4 (by decide +kernel) (by decide +kernel)
      (by simpa [exponentNeeded, h353, h57, h22, h13, h9, h7, h5, h4] using hdvd)
  by_cases h3 : 3 ≤ q
  · exact band_bound (a := 11) (k := 25) hq h3 (by decide +kernel) (by decide +kernel)
      (by simpa [exponentNeeded, h353, h57, h22, h13, h9, h7, h5, h4, h3] using hdvd)
  exact band_bound (a := 19) (k := 16) hq hq.two_le (by decide +kernel) (by decide +kernel)
    (by simpa [exponentNeeded, h353, h57, h22, h13, h9, h7, h5, h4, h3] using hdvd)

theorem penultimate_rate : nextRate (endpoint / 2) 2 = rate 2 18 := by
  have hpos : endpoint / 2 ≠ 0 := by rw [endpoint, A279609Product.terminal_product]; decide +kernel
  have hlo : 2 ^ 18 ∣ endpoint / 2 := by rw [endpoint, A279609Product.terminal_product]; decide +kernel
  have hhi : ¬ 2 ^ 19 ∣ endpoint / 2 := by rw [endpoint, A279609Product.terminal_product]; decide +kernel
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hpos] at hlo hhi
  unfold nextRate
  rw [show (endpoint / 2).factorization 2 = 18 by omega]

/-- Compare consecutive chosen rates, starting with an initial strict upper bound. -/
def Adjacent (u : ℕ) (ceiling : ℝ) : List ℕ → Prop
  | [] => True
  | p :: ps => nextRate u p < ceiling ∧ Adjacent (u * p) (nextRate u p) ps

private theorem order_with_terminal (ps : List ℕ) {u p : ℕ} {ceiling : ℝ}
    (h : Adjacent u ceiling (ps ++ [p]))
    (ht : ∀ q : ℕ, q.Prime → nextRate (u * ps.prod * p) q < nextRate (u * ps.prod) p) :
    Ordered u ceiling (ps ++ [p]) := by
  induction ps generalizing u ceiling with
  | nil =>
    refine ⟨h.1, ?_⟩
    change ∀ q : ℕ, q.Prime → nextRate (u * p) q < nextRate u p
    simpa only [List.prod_nil, Nat.mul_one] using ht
  | cons k ps ih =>
    exact ⟨h.1, ih h.2 (by simpa only [List.prod_cons, Nat.mul_assoc] using ht)⟩

open A279609Product

private theorem last_split : multipliers.dropLast ++ [2] = multipliers :=
  List.dropLast_append_getLast? 2 (show 2 ∈ multipliers.getLast? by decide +kernel)

theorem order_of_adjacent (h : Adjacent 2 1 multipliers) : Ordered 2 1 multipliers := by
  have hv : 2 * multipliers.dropLast.prod * 2 = endpoint := by
    unfold endpoint
    conv_rhs => rw [← last_split, List.prod_append, List.prod_cons, List.prod_nil, Nat.mul_one]
    exact Nat.mul_assoc _ _ _
  have hu : 2 * multipliers.dropLast.prod = endpoint / 2 := by rw [← hv, Nat.mul_div_cancel _ (by decide)]
  rw [← last_split]
  apply order_with_terminal
  · rwa [last_split]
  · intro q hq
    rw [hv, hu, penultimate_rate]
    exact terminal_rates hq

theorem h1_of_adjacent_and_gaps (h : Adjacent 2 1 multipliers) (hg : GapTests 2 multipliers) :
    OMA.R_oeis_a279609_R1.H1 := h1_of_ordered_and_gaps (order_of_adjacent h) hg

end A279609Terminal

namespace A279609FirstSteps
open A279609Certificate A279609StepProof Real OMA.S_oeis_a279609
open ArithmeticFunction (sigma)

private lemma ratio_lt {x y : ℝ} {k : ℕ} (hx : 0 < x) (hy : 1 < y) (hk : 0 < k)
    (h : x^k < y) : log x / log y < 1/(k:ℝ) := by
  have l := log_lt_log (pow_pos hx k) h
  rw [log_pow] at l
  apply (div_lt_div_iff₀ (log_pos hy) (by exact_mod_cast hk : (0:ℝ) < k)).mpr
  simpa only [one_mul, mul_comm (log x)] using l

private lemma lt_ratio {x y : ℝ} {k : ℕ} (hy : 1 < y) (hk : 0 < k)
    (h : y < x^k) : 1/(k:ℝ) < log x / log y := by
  have l := log_lt_log (zero_lt_one.trans hy) h
  rw [log_pow] at l
  apply (div_lt_div_iff₀ (by exact_mod_cast hk : (0:ℝ) < k) (log_pos hy)).mpr
  simpa only [one_mul, mul_comm (log x)] using l

private theorem at_two_three : nextRate 2 3 = log (4/3) / log 3 := by
  unfold nextRate
  rw [Nat.prime_two.factorization, Finsupp.single_eq_of_ne (by decide : (3:ℕ) ≠ 2),
    rate_formula Nat.prime_three]
  norm_num
private theorem at_two_two : nextRate 2 2 = log (7/6) / log 2 := by
  unfold nextRate
  rw [Nat.prime_two.factorization, Finsupp.single_eq_same, rate_formula Nat.prime_two]
  norm_num [show sigma 1 2 = 3 by decide]
private theorem at_six_two : nextRate 6 2 = nextRate 2 2 := by
  unfold nextRate
  rw [show (6:ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.prime_three.factorization, Finsupp.single_eq_of_ne (by decide : (2:ℕ) ≠ 3)]
  simp
private theorem at_six_three : nextRate 6 3 = log (13/12) / log 3 := by
  unfold nextRate
  rw [show (6:ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.prime_three.factorization, Nat.prime_two.factorization,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (3:ℕ) ≠ 2)]
  rw [rate_formula Nat.prime_three]
  norm_num [show sigma 1 3 = 4 by decide]

/-- At 2, the cut 1/4 separates the candidates 2 and 3. -/
theorem best_two : Best 2 3 := by
  refine ⟨Nat.prime_three, fun q hq hne => ?_⟩
  change nextRate 2 q < nextRate 2 3
  rw [at_two_three]
  by_cases heq : q = 2
  · subst q
    rw [at_two_two]
    exact (ratio_lt (k := 4) (by norm_num) (by norm_num) (by decide) (by norm_num)).trans
      (lt_ratio (by norm_num) (by decide) (by norm_num))
  · have hqt : 3 < q := by have := hq.two_le; omega
    have h := rate_beyond (by decide : 1 < 3) hq hqt ((2:ℕ).factorization q)
    convert h using 2 <;> norm_num

/-- At 6, the cut 1/5 separates the next factor 2 from all its competitors. -/
theorem best_six : Best 6 2 := by
  refine ⟨Nat.prime_two, fun q hq hne => ?_⟩
  change nextRate 6 q < nextRate 6 2
  rw [at_six_two, at_two_two]
  apply lt_trans _ (lt_ratio (k := 5) (by norm_num) (by decide) (by norm_num))
  by_cases heq : q = 3
  · subst q
    rw [at_six_three]
    exact ratio_lt (by norm_num) (by norm_num) (by decide) (by norm_num)
  · have hqt : 4 < q := by
      have h4 : q ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hq)
      have := hq.two_le
      omega
    apply (rate_beyond (by decide : 1 < 4) hq hqt _).trans
    exact ratio_lt (by norm_num) (by norm_num) (by decide) (by norm_num)

theorem first_floor_step : F 2 ≤ F 6 := by
  have hexp : exp (3/2) < 5 := by
    have he : exp 1 ≤ 11/4 := (exp_one_lt_d9.trans (by norm_num)).le
    have hc := pow_le_pow_left₀ (exp_pos 1).le he 3
    have hpow : exp (3/2)^2 = exp 1 ^ 3 := by
      rw [← exp_nat_mul, ← exp_nat_mul]
      norm_num
    nlinarith only [hc,hpow,sq_nonneg (exp (3/2)-5)]
  have hl : log (3/2) ≤ 1/2 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)]
  have hg : (3:ℝ)/2 + exp (3/2) * log (3/2) - 3 < 1 := by
    linarith only [mul_le_mul_of_nonneg_left hl (exp_pos (3/2)).le, hexp]
  rw [exceptional_floors.1, floor_realGap]
  apply Int.floor_le_iff.mpr
  simpa only [realGap, show (harmonic 2 : ℝ) = 3/2 by norm_num, show sigma 1 2 = 3 by decide,
    Nat.cast_ofNat, Int.cast_zero, zero_add] using hg

theorem first_two : A279609Trace.Steps 2 [3,2] := by
  exact ⟨best_two, first_floor_step, best_six, exceptional_floors.1.le.trans exceptional_floors.2.ge, trivial⟩

open A279609Product A279609Terminal

/-- The first two transitions and the terminal comparison are closed. -/
theorem h1_after_first_two
    (h : Adjacent 12 (nextRate 6 2) (multipliers.drop 2))
    (hg : GapTests 12 (multipliers.drop 2)) : OMA.R_oeis_a279609_R1.H1 := by
  have hsplit : multipliers = 3 :: 2 :: multipliers.drop 2 := rfl
  have hfirst : nextRate 2 3 < 1 := by
    rw [at_two_three, div_lt_one (log_pos (by norm_num : (1:ℝ) < 3))]
    exact log_lt_log (by norm_num) (by norm_num)
  have hsecond : nextRate 6 2 < nextRate 2 3 := by
    rw [at_six_two]
    exact best_two.2 2 Nat.prime_two (by decide)
  have hall : Adjacent 2 1 multipliers := by
    rw [hsplit]
    exact ⟨hfirst, hsecond, h⟩
  have hordered := order_of_adjacent hall
  rw [hsplit] at hordered
  have hpr : ∀ q ∈ multipliers.drop 2, Nat.Prime q :=
    fun _ hq => trace_primes (List.mem_of_mem_drop hq)
  have htail := (steps_of_checks (multipliers.drop 2) (by decide : 0 < 12) hpr hordered.2.2 hg).2
  apply A279609Trace.h1_of_steps
  rw [hsplit]
  exact ⟨best_two, first_floor_step, best_six, exceptional_floors.1.le.trans exceptional_floors.2.ge, htail⟩

end A279609FirstSteps

/-
For each remaining multiplication n ↦ n*p the certificate records the old
valuation a, a binary exponent b for n*p, and two binary exponents enclosing
the logarithm of its harmonic number. Integer powers are compared by the kernel.
The real bounds are proved below, including both directions of rounding.

The scaled gap is 1048576 * 409600000 * (H + exp H * log H - sigma).
The comparison keeps the two sigma terms on opposite sides so every numerical
test uses natural numbers. The data are consumed in the order of multipliers.
-/
namespace A279609Replay

def scale : Nat := 1048576
def weight : Nat := 409600000
def unitGap : Nat := scale * weight
def resolution (n : Nat) : Nat := if n < 549755813888 then 64 else 1
def hLow (n b : Nat) : Nat := b * 726817 / resolution n + 605217
/-- Two extra units cover rounding the log bound and the 1/n term. -/
def hHigh (n b : Nat) : Nat := (b+1) * 726818 / resolution n + 605293 + scale / n

def lower (n b j : Nat) : Nat :=
  weight * hLow n b + (4*n+1) * 178100 * j * 726817

def upper (n b k : Nat) : Nat :=
  weight * hHigh n b + 4*(n+1) * 178114 * k * 726818

/-- The second pair of tests uses 1048576 = 2^20 and 20480 = 20 * 1024. -/
def boundsOK (n b j k : Nat) : Bool :=
  (1 <<< b) ≤ n ^ resolution n && n ^ resolution n ≤ (1 <<< (b+1)) &&
  (1 <<< (20480 + j)) ≤ hLow n b ^ 1024 &&
  hHigh n b ^ 1024 ≤ (1 <<< (20480 + k))

/-- For mixed comparisons, t is a positive power of two. Compare the
old prime to 2^(b/t) and the new prime to 2^(a/t). -/
def rateOK (r d p m z : Nat) : Bool :=
  if z = 0 then r == d && p == m && r < p
  else
    let t := 2 ^ (z % 32 - 1)
    let a := z / 32 % 1048576
    let b := z / 33554432
    r ^ t ≤ (1 <<< b) && (1 <<< a) ≤ p ^ t &&
      (2*m+1) * (2*d+1) * b < ((2*m+1)^2 - 1) * a

def geom (p : Nat) : Nat → Nat
  | 0 => 1
  | a+1 => p * geom p a + 1

structure State where
  n : Nat
  total : Nat
  prime : Nat
  denom : Nat
  high : Nat

def idx (c : Nat) := c / 32 % 131072
def leftIdx (c : Nat) := c / 4194304 % 32768
def rightIdx (c : Nat) := leftIdx c + c / 137438953472 % 512
def advance (s : State) (p c : Nat) : State :=
  let g := geom p (c % 32)
  ⟨s.n*p, s.total/g*(p*g+1), p, p*g, upper (s.n*p) (idx c) (rightIdx c)⟩

def valid (s : State) (p c : Nat) : Bool :=
  let v := advance s p c
  (s.n % p^(c%32) == 0) && (s.n % p^(c%32+1) != 0) &&
  rateOK s.prime s.denom p v.denom (c / 70368744177664) &&
  boundsOK v.n (idx c) (leftIdx c) (rightIdx c) &&
  s.high + unitGap * v.total ≤ lower v.n (idx c) (leftIdx c) + unitGap * s.total

def start : State := ⟨12,28,2,6,12770619520336384⟩

def verify (s : State) : List Nat → List Nat → Bool
  | [], _ => true
  | _::_, [] => false
  | p::ps, c::cs => valid s p c && verify (advance s p c) ps cs

def digits (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => x % base :: digits base k (x/base)

/-- Little-endian blocks of 64 records, each 96 bits. Low to high:
5 valuation bits, 17 for b, 15 for the lower log index, 9 for the increment,
then a comparison witness (zero for ordered first occurrences). -/
def certWords : List Nat := [
  0x220003d940c7cac027e000001f00010900c7c280270100000000000000c7bc80266000000000000000c7b400258000000000000000c7aa40248000000000000000c7a14023a000000000000000c796c022a000000000000000c78c0021a00000108001d900e7824020c000007680041180e778401fe100000000000000e771001f4000000000000000e766801e600000168003a140e75bc01d8000000e800058c1074f001c8200000000000001074bc01c4000000080003841073e801b4000000e800020c10732801a68000000000000010730c01a4000000000000001272440196000000000000001071780188000000000000001270a0017a00000000000000126fc4016c00000000000000126edc015e00000000000000146dec015000000000000000146d18014400003b3806a8a8146c140136000001a8000e90166b04012810000000000000166a8c012200000658019e20186968011400000068000188186838010640000020000c8c1a68080104000001980004101a66f400f8700000380006081a66c400f600000c68006e9c1c656c00e8100000000000001c64d400e2000000000000001c639400d6000000000000001e620800c8000004a800bd9c20609c00bc000002f8001294245f1800b020000000000000245e9400ac00000000000000265cec00a0000000100005882a5b240094000000580001082c598c008a600000000000002c593800880000000000000030571c007c0000019800531836553000720000003000018838531c0068300004f8002c983c52380064100000000000003e5148006000000010000488444ecc005600000028000084044c20131c50000000000000044b88129c0000000000000002489c1058000004a800829c04457c0e3a000000680009100442040c2e100010000195a8043fc40b0420000020000084043e200a3a40000000000000043d0409ba0000000800018404385c07e0000000180000840632f8062630000068000b1006312405a600000010000188082b0c043e100000280001080c26c403742000000800010412239402f40,
  0x6926c0668000006f001239c06922c065600000490001b940491ec0644200004f80091980691d4063e0001229009e8ac069190062c1000000000000006916c0622000000000000000691280610000000000000000690e405fe0000000000000006909405ea0000000000000006905005d80000000000000006901005c800000000000000068fc805b600000000000000068f8005a400000138002390068f34059200000470002694068ee8058010000000000000068ec0057600000100008d98068e740564000011b800201c068e240552a0000000000000068e1c055000000000000000088dcc053e00000000000000068d88052e00000000000000068d38051c00000000000000068ce4050a00000000000000088c9004f800000000000000088c3c04e600000000000000088bf004d600000000000000068b9c04c400000000000000068b4404b200000000000000088af404a200000000000000068a9c049000000000000000068a40047e000000000000000889ec046e0000000000000008898c045c0000000000000008892c044a000000000000000688d8043a0000000000000008887404280000000000000006881c0418000000000000000887b404060000000000000008875803f6000000000000000686fc03e60000000000000008869003d40000000000000008862c03c4000000000000000885cc03b4000000000000000a855803a2000002480042140884f403920000010800090c08848c0382100000000000000a84480378000000000000000a83dc0368000000000000000a83700358000000000000000a83000348000000000000000a82900338000000000000000a820c0326000000000000000a81980316000000080004040a81200306000000400000840a80a402f6900000000000000a809402f4000000000000000a801402e4000000000000000a7f9402d400000258007d980c7f2002c6000007d80025180a7e9c02b6300000000000000a7e6802b0000000000000000a7df002a20000033000f99c0c7d600292000003e0000c940c7cd002825,
  0x49e840ad200000ab8013b9c069e5c0ac0000009e0005598049e340aac100004a8013b9c049e180aa0000027680094a0049dec0a8c40000000000000049de40a8800000000000000049db80a74000003b8009d18049d8c0a60000004e8001d94049d640a4e20000000000000069d500a4600000000000000049d240a3200000000000000049cf80a1e00000000000000049cd00a0c00000000000000049ca009f800000000000000069c7009e400000000000000049c4409d000000040002690049c1809be0000013800020c049be809aab0000000000000049be409a800000000000000049bb4099400000000000000049b84098000000000000000049b58096e00000168004d14049b28095a000026a800b3a0069af4094630000000000000049aec094200000000000000069ab8092e00000000000000049a88091a00000000000000069a58090800000000000000069a2408f4000005380099180699f008e00000132800a69c0499c408ce100000000000000499a808c40000000000000004997408b000000000000000049940089c00000000000000049910088a000000000000000498d80876000000000000000498a808640000000000000004987008500000000000000006983c083e00000000000000069804082a000000000000000697d008180000000000000006979808040000000000000006976407f20000000000000004973007e0000000000000000696f407cc000000000000000496c007ba0000000000000004968407a60000000000000006964c0794000000000000000496180782000000000000000695d8076e000000000000000695a0075c00000000000000049568074a000000000000000695280736000000000000000494f00724000000000000000694b407120000000000000006947807000000000000000004943806ec000000000000000493fc06da000000000000000693bc06c80000000000000006938006b60000000000000004933c06a2000000000000000692fc0690000006580249a00692bc067e0000124800329c06927c066c6,
  0x4a74c0fd60000000000000004a7300fc20000000000000004a7100fac0000000000000002a6f40f980000000000000002a6d40f820000000000000004a6b40f6e0000000000000002a6980f5a0000000000000004a6740f440000000000000002a6580f300000000000000004a6340f1a0000000000000002a6180f060000000000000004a5f80ef20000000000000004a5d40edc0000000000000002a5b80ec80000000000000004a5980eb40000000000000004a5740e9e0000000000000004a5540e8a0000000000000004a5340e760000000000000004a5100e600000000000000004a4f00e4c0000000000000004a4d00e380000000000000004a4b00e240000163802902004a48c0e0e00000a4000589804a46c0dfa1000000000000004a45c0df00000000000000004a4380dda0000000000000004a4140dc60000000000000004a3f40db20000000000000002a3d40d9e0000000000000004a3ac0d880000000000000002a38c0d740000000000000004a3680d600000000000000004a3440d4c0000000000000004a3240d380000000000000004a3000d240000000000000004a2d80d0e0000000000000004a2b40cfa0000000000000004a2900ce60000000000000004a26c0cd20000000000000004a2480cbe0000000000000004a2240caa0000000000000004a2000c960000000000000004a1dc0c820000000000000004a1b80c6e0000000000000002a1900c580000000000000004a1680c440000000000000004a1440c300000000000000004a11c0c1c0000000000000004a0f80c080000000000000004a0d00bf4000002b800501404a0a80be000000a0000569804a0840bcc1000000000000004a0700bc20000000000000004a0480bae0000000000000004a0200b9a00000000000000049ff80b8600000000000000049fd00b7200000000000000049fa80b5e00000000000000049f800b4a00000000000000049f540b3600000000000000049f2c0b2200000000000000049f040b0e00000000000000049ed80afa00000000000000049eb00ae60,
  0x2adcc14fa0000000000000002adb414e40000000000000004ad9814ce0000000000000004ad8014b80000000000000002ad6c14a40000000000000002ad54148e0000000000000004ad3814780000000000000004ad2014620000000000000004ad08144c0000000000000004acf014380000000000000004acd814220000000000000002acc0140c0000000000000004aca413f60000000000000004ac8c13e00000000000000004ac7413cc0000000000000002ac5c13b60000000000000004ac4013a00000000000000002ac28138a0000000000000002ac1013760000000000000004abf413600000000000000002abdc134a0000000000000002abc413360000000000000004aba813200000000000000004ab8c130a0000000000000004ab7412f60000000000000002ab5c12e00000000000000004ab4012ca0000000000000004ab2412b40000000000000004ab0c12a00000000000000004aaf0128a0000000000000004aad812760000000000000004aabc12600000000000000004aaa0124a0000000000000002aa8812360000000000000002aa6c12200000000000000002aa50120a0000000000000004aa3411f60000000000000004aa1811e00000000000000004a9fc11ca00000b7801531c02a9e411b600000400016ea004a9c411a010000a9800101804a9b81196c000000000000002a9b811940000000000000004a998117e0000000000000004a97c11680000000000000004a96011540000000000000004a944113e0000000000000004a928112a0000000000000004a90c11140000000000000004a8f011000000000000000002a8d410ea000065782a213004a8b810d60000151000329c04a89810c07000000000000004a89410bc0000000000000004a87810a80000000000000004a85810920000000000000004a83c107e0000000000000002a82010680000000000000002a80410540000000000000004a7e4103e0000000000000002a7c8102a0000000000000004a7a810140000000000000002a78c10000000000000000002a76c0fea0,
  0x4b30c1a5a0000000000000002b2fc1a440000000000000002b2e81a2e0000000000000002b2d41a180000000000000002b2c01a000000000000000002b2ac19ea0000000000000002b29819d40000000000000002b28419be0000000000000002b27019a80000000000000004b25c19920000000000000004b248197c0000000000000002b23419640000000000000002b220194e0000000000000002b20c19380000000000000002b1f819220000000000000002b1e4190c0000000000000004b1cc18f60000000000000004b1b818e00000000000000004b1a418ca0000000000000004b19018b40000000000000002b17c189e0000000000000004b16418860000000000000004b15018700000000000000002b13c185a0000000000000002b12818440000000000000004b110182e0000000000000004b0fc18180000000000000002b0e818020000000000000002b0d417ec0000000000000004b0bc17d60000000000000002b0a817c00000000000000002b09417aa0000000000000004b07c17940000000000000002b068177e000002f800581404b0501768000057f802f72404b03c17521000000000000004b03017460000000000000002b01c17300000000000000004b004171a0000000000000002aff017040000000000000004afd816ee0000000000000002afc416d80000000000000002afac16c20000000000000004af9416ac0000000000000002af8016960000000000000004af6816800000000000000004af50166a0000021000579402af3c165400015dc8082cac04af24163e2000000000000004af1c16360000000000000004af0416200000000000000002aef0160a0000000000000004aed815f60000178802b9a002aec415e000002b9801782002aeac15ca1000000000000002aea015be0000000000000002ae8815a80000000000000002ae7015920000000000000002ae58157c0000000000000004ae4015660000000000000004ae2815500000000000000002ae14153c0000000000000002adfc15260000000000000002ade415100,
  0x2b7741fe00000000000000002b7641fca0000000000000004b7501fb20000313805b6a404b7401f9c00002db80189a002b7301f841000000000000002b7281f780000000000000002b7181f620000000000000004b7041f4a0000000000000002b6f41f340000000000000002b6e41f1c0000000000000002b6d41f060000000000000004b6c01ef00000000000000002b6b01ed8000043f80b65a802b6a01ec200002d98010fa004b68c1eaa2000000000000002b6881ea20000000000000002b6781e8c0000000000000004b6641e740000000000000002b6541e5e0000000000000002b6441e480000000000000004b6301e300000000000000002b6201e1a0000000000000002b6101e040000000000000004b5fc1dec0000000000000002b5ec1dd60000000000000004b5d81dbe0000000000000002b5c81da80000000000000002b5b81d920000000000000002b5a41d7a0000000000000002b5941d640000000000000004b5801d4e0000000000000002b5701d360000000000000004b55c1d200000000000000002b54c1d0a0000000000000004b5381cf20000000000000002b5281cdc0000000000000004b5141cc60000000000000002b5041cae0000000000000004b4f01c980000000000000002b4e01c820000000000000002b4cc1c6a0000000000000004b4b81c540000000000000002b4a81c3e0000184802d0a004b4941c2800000b4800611804b4801c101000000000000002b4781c040000000000000004b4641bee0000000000000002b4541bd80000000000000004b4401bc20000000000000004b42c1baa0000000000000002b41c1b940000000000000004b4081b7e0000000000000004b3f41b680000000000000004b3e01b500000000000000002b3d01b3a0000000000000004b3bc1b240000000000000004b3a81b0e0000000000000002b3981af80000000000000002b3841ae00000000000000002b3701aca0000000000000004b35c1ab40000000000000004b3481a9e0000000000000002b3381a880000000000000004b3201a700,
  0x2bb38258a0000000000000004bb2825720000000000000002bb1c255a0000000000000004bb0c25440000000000000002bb00252c0000000000000002baf025140000000000000004bae024fe0000000000000002bad424e60000000000000002bac424ce0000000000000002bab824b80000000000000002baa824a00000000000000002ba9824880000000000000004ba8824720000000000000002ba7c245a0000000000000002ba6c24420000000000000004ba5c242c0000000000000002ba5024140000000000000002ba4023fc0000000000000002ba3023e60000000000000004ba2023ce0000000000000002ba1423b80000000000000002ba0423a00000000000000002b9f423880000000000000004b9e423720000000000000004b9d4235a0000000000000002b9c823440000000000000002b9b8232c0000000000000002b9a823140000000000000004b99822fe0000000000000004b98822e60000000000000002b97c22d00000000000000002b96c22b80000000000000002b95c22a00000000000000002b94c228a0000000000000002b93c22720000000000000004b92c225c0000000000000004b91c22440000000000000002b910222e0000000000000002b90022160000000000000002b8f022000000000000000002b8e021e80000000000000002b8d021d00000000000000002b8c021ba0000000000000002b8b021a20000000000000002b8a0218c0000000000000002b89021740000318805c0a402b880215e00002e08018c2002b87021461000000000000002b868213a0000000000000002b85821240000000000000002b848210c0000000000000002b83820f60000000000000002b82820de0000010000b79802b81820c8000016f800201c02b80820b0d000000000000004b80420ae0000000000000004b7f420980000000000000004b7e420800000000000000004b7d4206a0000000000000002b7c420520000000000000002b7b4203c0000000000000002b7a420240000000000000002b794200e0000000000000002b7841ff80,
  0x2be8c2b5a0000000000000002be802b420000000000000004be702b2a0000000000000002be642b120000000000000002be582afa0000000000000002be4c2ae20000066800be1802be402acc000002f800199002be342ab41000000000000002be2c2aa60000000000000004be1c2a8e0000000000000004be102a780000000000000002be042a600000000000000002bdf82a480000000000000002bdec2a300000000000000004bddc2a180000000000000002bdd02a000000000000000002bdc429e80000000000000002bdb829d20000000000000004bda829ba0000000000000002bd9c29a20000000000000002bd90298a0000000000000004bd8029720000000000000002bd74295a0000000000000002bd6829440000000000000002bd5c292c0000000000000004bd4c29140000000000000002bd4028fc0000000000000004bd3028e40000000000000004bd2428ce0000000000000002bd1828b60000000000000002bd0c289e0000000000000002bcfc28860000000000000002bcf0286e0000000000000002bce428580000000000000002bcd428400000000000000002bcc828280000000000000004bcb828100000000000000002bcac27f80000000000000002bca027e20000000000000002bc9027ca0000000000000002bc8427b20000000000000002bc74279a0000000000000002bc6827820000000000000004bc58276c0000000000000002bc4c27540000000000000004bc3c273c0000000000000002bc3027240000000000000002bc24270e0000000000000002bc1426f60000000000000002bc0826de0000000000000002bbf826c60000065000bb9802bbec26b00000177800c99c02bbdc26981000000000000004bbd4268c0000000000000002bbc826740000000000000002bbb8265c0000000000000004bba826440000000000000002bb9c262e0000000000000002bb9026160000000000000002bb8025fe0000000000000002bb7425e80000000000000002bb6425d00000000000000004bb5425b80000000000000002bb4825a00,
  0x182380cf3ac02c17031241000000000000002c16c31180000000000000002c16031000000000000000002c15430e80000000000000002c14830d00000000000000002c13c30b80000000000000004c13030a00000000000000002c12830880000000000000002c11c30700000000000000002c11030580000000000000002c104303e0000000000000002c0f830260000000000000002c0ec300e0000000000000002c0e02ff60000000000000002c0d42fde0000000000000002c0c82fc60000000000000004c0bc2fae0000000000000004c0b02f960000000000000002c0a82f7e0000000000000002c09c2f660000000000000002c0902f4e0000000000000002c0842f360000000000000002c0782f1e0000000000000002c06c2f060000000000000002c0602eee0000000000000002c0542ed60000000000000002c0482ebe0000000000000002c03c2ea60000000000000002c0302e8e0000000000000002c0242e760000000000000002c0182e5e0000000000000002c00c2e460000000000000002c0002e2e0000000000000002bff42e160000000000000002bfe82dfe0000000000000002bfdc2de60000000000000002bfd02dce0000000000000002bfc42db60000000000000002bfb82d9e0000000000000002bfac2d860000000000000002bfa02d6e0000000000000002bf942d560000000000000002bf882d3e0000000000000002bf7c2d260000000000000002bf702d0e0000000000000002bf642cf60000000000000002bf582ce00000065802fc2002bf4c2cc800017df8032bac02bf402cb08000000000000002bf3c2cac0000000000000002bf302c940000000000000002bf242c7c0000000000000002bf182c640000000000000002bf0c2c4c0000000000000002bf002c340000000000000002bef42c1e0000000000000002bee82c060000000000000004bed82bee0000000000000002becc2bd60000000000000002bec02bbe0000000000000002beb42ba60000000000000002bea82b8e0000095002f9a002be9c2b7600002f980094a004be8c2b5e5,
  0x2c40c37060000000000000004c40036ee0000000000000002c3f836d60000000000000002c3ec36bc0000000000000002c3e436a40000000000000002c3d8368c0000000000000002c3d036740000000000000002c3c4365c0000000000000002c3b836420000000000000002c3b0362a0000000000000002c3a436120000000000000002c39c35fa0000000000000002c39035e00000000000000002c38435c80000000000000002c37c35b000002438061a2402c37035980000186800909c04c36435802000000000000004c36035760000000000000002c358355e0000000000000002c34c35460000000000000002c344352e0000000000000002c33835140000000000000002c32c34fc0000000000000002c32434e40000000000000002c31834cc0000000000000004c30c34b40000000000000004c300349a0000000000000002c2f834820000000000000002c2ec346a0000000000000002c2e434520000000000000002c2d8343a0000000000000002c2cc342200006eb81852ac04c2c0340800001858006e9c02c2b833f03000000000000002c2b433ea0000000000000004c2a833d20000000000000004c29c33b8000005a001849c02c29433a00000309800b3a002c28833884000000000000004c28433820000000000000002c27c336a0000000000000002c27033520000000000000004c264333a0000000000000002c25c33220000000000000002c250330a0000000000000002c24432f00000000000000002c23832d80000000000000002c23032c00000000000000002c22432a80000000000000002c21832900000000000000004c20c32780000000000000002c20432600000000000000002c1f832480000000000000002c1ec32300000000000000002c1e032160000000000000004c1d431fe0000000000000002c1cc31e60000000000000002c1c031ce0000000000000002c1b431b60000000000000002c1a8319e0000000000000004c19c31860000000000000002c194316e0000000000000002c18831560000034000609402c17c313e0,
  0x2c6743d0e0000000000000002c6683cf40000000000000002c6603cdc0000000000000002c6583cc40000000000000002c64c3caa0000000000000002c6443c920000000000000004c6383c780000000000000002c6303c600000000000000002c6283c480000000000000002c61c3c2e0000000000000002c6143c160000800062f7b404c6083bfc0000031800041002c6003be4e000000000000002c6003be20000000000000002c5f83bca0000000000000002c5ec3bb00000000000000002c5e43b980000000000000004c5d83b800000000000000002c5d03b660000000000000002c5c83b4e0000000000000004c5bc3b360000000000000002c5b43b1c0000000000000004c5a83b040000000000000002c5a03aec0000000000000002c5983ad20000000000000002c58c3aba0000000000000002c5843aa20000000000000002c5783a880000000000000002c5703a700000000000000002c5683a580000000000000002c55c3a3e0000000000000002c5543a260000000000000002c5483a0e00001a6803142002c54039f40000314801a62002c53439dc1000000000000002c53039ce0000000000000004c52439b60000000000000002c51c399e0000000000000004c51039840000000000000002c508396c0000000000000002c50039540000000000000002c4f4393c0000000000000002c4ec39220000000000000002c4e0390a0000000000000002c4d838f20000000000000002c4cc38d80000000000000002c4c438c00000000000000002c4b838a80000000000000002c4b0388e0000000000000002c4a438760000000000000002c49c385e0000000000000002c49038460000000000000004c484382c0000000000000002c47c38140000000000000002c47437fc0000000000000002c46837e40000000000000004c45c37ca0000000000000002c45437b20000000000000004c448379a0000000000000002c44037800000000000000002c43437680000000000000002c42c37500000000000000002c42037380000000000000004c414371e0,
  0x2c8a843320000000000000002c8a043180000000000000002c89843000000000000000002c89042e60000000000000002c88842ce0000000000000002c87c42b40000000000000002c874429c0000000000000002c86c42820000000000000002c864426a0000000000000002c85c42500000000000000002c85442380000000000000002c848421e0000000000000002c84042060000000000000002c83841ec0000000000000002c83041d40000000000000002c82841ba0000000000000004c81c41a20000000000000002c81441880000000000000002c80c41700000000000000002c80441560000000000000002c7fc413e0000d5f818f8ac02c7f04124000018f800d59c02c7e8410c1000000000000002c7e440fe0000000000000002c7dc40e60000000000000004c7d040cc0000000000000004c7c840b40000000000000002c7c0409a0000000000000002c7b840820000000000000002c7b040680000000000000004c7a440500000000000000002c79c40360000000000000002c794401e0000000000000002c78c40040000000000000004c7803fec0000000000000002c7783fd20000000000000002c7703fba0000000000000002c7683fa00000000000000004c75c3f880000000000000002c7543f700000000000000002c74c3f560000000000000002c7443f3e0000000000000002c7383f240000000000000002c7303f0c0000000000000002c7283ef20000000000000004c71c3eda0000000000000002c7143ec00001aa2831b8b002c70c3ea800000c70006a9802c7043e901000000000000004c6fc3e820000000000000002c6f43e6a0000000000000002c6ec3e500000000000000004c6e03e380000000000000002c6d83e1e0000000000000002c6d03e060000000000000004c6c43dec0000000000000002c6bc3dd40000000000000002c6b43dbc0000000000000002c6ac3da20000000000000002c6a03d8a0000000000000002c6983d700000000000000002c6903d580000000000000004c6843d400000000000000002c67c3d260,
  0x2cab449660000000000000002caac494e00001b180329a002caa449340000195000d89c02ca9c491a1000000000000002ca98490e0000000000000002ca9048f40000000000000002ca8848da0000000000000002ca8048c20000000000000002ca7848a80000000000000002ca70488e0000000000000002ca6848760000000000000002ca60485c0000000000000004ca5448420000000000000002ca50482a0000000000000004ca4448100000000000000002ca4047f80000000000000004ca3447de0000000000000004ca2c47c40000000000000004ca2447ac0000000000000004ca1c47920000000000000002ca1447780000000000000002ca0c47600000000000000002ca0447460000000000000002c9fc472e0000000000000002c9f447140000000000000002c9ec46fa0000000000000002c9e446e20000000000000002c9dc46c80000000000000002c9d446b00000000000000002c9cc46960000000000000002c9c4467c0000000000000002c9bc46640000000000000002c9b4464a000006c000c99802c9ac46300000193000d79c02c9a446181000000000000004c99c460a0000000000000004c99445f20000000000000002c98c45d80000000000000002c98445be0000000000000002c97c45a60000000000000002c974458c0000000000000002c96c45740000000000000002c964455a0000000000000002c95c45400000000000000002c95445280000000000000004c948450e0000000000000004c94044f60000000000000002c93844dc0000000000000002c93044c40000000000000002c92844aa0000000000000002c92044900000000000000002c91844780000000000000002c910445e0000000000000002c90844460000000000000004c8fc442c0000000000000004c8f444140000000000000002c8ec43fa0000000000000002c8e443e20000000000000002c8dc43c80000000000000002c8d443b00000000000000002c8cc43960000000000000002c8c4437c0000000000000004c8b843640000000000000002c8b0434a0,
  0x4cc984fb60000000000000002cc944f9e0000000000000002cc8c4f840000000000000002cc844f6a0000000000000002cc7c4f500000000000000002cc744f360000000000000004cc6c4f1e0000000000000002cc684f040000000000000002cc604eea0000000000000002cc584ed00000000000000002cc504eb80000000000000002cc484e9e0000000000000002cc404e8400000da801981c02cc384e6a000066000368a404cc304e521000000000000004cc2c4e440000000000000002cc284e2a0000000000000002cc204e100000000000000002cc184df80000000000000002cc104dde0000000000000002cc084dc40000000000000002cc004daa0000000000000002cbf84d920000000000000002cbf04d780000000000000004cbe84d5e0000000000000004cbe04d440000000000000002cbdc4d2c0000000000000002cbd44d120000000000000002cbcc4cf80000000000000002cbc44cde0000000000000002cbbc4cc60000000000000002cbb44cac0000000000000002cbac4c920000000000000002cba44c7a0000000000000002cb9c4c600000000000000004cb944c460000000000000004cb8c4c2c0000000000000002cb884c140000000000000002cb804bfa0000000000000002cb784be00000000000000002cb704bc80000000000000002cb684bae0000000000000002cb604b940000000000000002cb584b7a0000000000000002cb504b620000000000000002cb484b480000000000000002cb404b2e0000000000000002cb384b160000000000000002cb304afc0000000000000002cb284ae20000000000000002cb204aca0000000000000002cb184ab00000000000000002cb104a960000000000000004cb084a7e0000000000000004cb004a640000000000000004caf84a4a0000000000000002caf44a320000000000000002caec4a180000000000000004cae049fe0000000000000002cadc49e60000000000000002cad449cc0000000000000002cacc49b20000000000000002cac4499a0000000000000002cabc49800,
  0x2ce6456220000000000000002ce5c56080000000000000004ce5455ee0000000000000002ce5055d40000000000000002ce4855ba0000000000000002ce4055a00000000000000002ce3c55880000000000000002ce34556e0000000000000002ce2c55540000000000000002ce24553a0000000000000002ce2055200000000000000002ce1855060000000000000002ce1054ec0000000000000002ce0854d20000000000000004ce0054b80000000000000002cdfc54a00000000000000002cdf454860000000000000002cdec546c0000000000000002cde854520000000000000002cde054380000000000000002cdd8541e0000000000000002cdd054040000000000000002cdcc53ec0000000000000002cdc453d20000000000000002cdbc53b80000000000000002cdb4539e0000000000000002cdac53840000000000000002cda8536a0000000000000002cda053500000000000000002cd9853380000000000000002cd90531e0000000000000004cd8853040000000000000002cd8452ea0000000000000002cd7c52d00000000000000002cd7452b60000000000000004cd6c529e0000000000000002cd6852840000000000000002cd60526a0000000000000002cd5852500000000000000002cd5052360000000000000002cd48521c0000000000000002cd4452040000000000000002cd3c51ea0000000000000002cd3451d00000000000000002cd2c51b60000000000000002cd24519c0000000000000002cd2051840000000000000002cd18516a0000000000000002cd1051500000000000000002cd0851360000000000000002cd00511c0000000000000004ccf851040000000000000002ccf450ea0000000000000002ccec50d00000000000000002cce450b60000000000000002ccdc509c0000000000000002ccd450840000000000000004cccc506a0000000000000002ccc850500000000000000002ccc050360000000000000002ccb8501c0000000000000002ccb050040000000000000002cca84fea0000000000000002cca04fd00,
  0x2d0105c9a0000000000000002d0085c800000000000000002d0045c660000000000000002cffc5c4c0000000000000004cff45c320000000000000002cff05c180000000000000002cfe85bfe0000000000000002cfe45be40000000000000002cfdc5bca0000000000000002cfd45bb00000000000000002cfd05b960000000000000002cfc85b7c0000000000000002cfc05b620000000000000002cfbc5b480000000000000002cfb45b2e0000000000000002cfb05b160000000000000002cfa85afc0000000000000002cfa05ae20000000000000002cf9c5ac80000000000000002cf945aae0000000000000002cf8c5a940000000000000002cf885a7a0000000000000002cf805a600000000000000002cf785a460000000000000002cf745a2c0000000000000002cf6c5a120000000000000002cf6459f80000000000000002cf6059de0000000000000002cf5859c40000000000000002cf5059aa0000000000000002cf4c59900000000000000002cf4459760000000000000002cf3c595c0000000000000002cf3859420000000000000002cf3059280000000000000002cf28590e0000000000000002cf2458f40000000000000002cf1c58da0000000000000002cf1458c20000000000000002cf1058a80000000000000002cf08588e0000000000000002cf0058740000000000000004cef8585a0000000000000002cef458400000000000000002ceec58260000000000000004cee4580c0000000000000002cee057f20000000000000002ced857d80000000000000002ced057be0000000000000002cecc57a40000000000000002cec4578a0000000000000002cebc57720000000000000002ceb857580000000000000002ceb0573e0000000000000002cea857240000000000000004cea0570a0000000000000002ce9c56f00000000000000002ce9456d60000000000000002ce8c56bc0000000000000004ce8456a20000000000000002ce8056880000000000000002ce7856700000000000000004ce7056560000000000000002ce6c563c0,
  0x1a3000766ac02d19c63023000000000000002d19862fa0000000000000002d19462e00000000000000002d18c62c60000000000000002d18862ac0000000000000002d18062920000000000000002d17c62780000000000000002d174625e0000000000000002d1706244000037f0068aa402d168622a0000d15806fd2802d16462101000000000000002d16062020000000000000002d15861e80000000000000002d15461cc0000000000000002d14c61b20000000000000004d14461980000000000000002d140617e0000000000000004d13861640000000000000002d134614a0000000000000002d12c61300000000000000002d12861160000000000000002d12060fc0000000000000002d11c60e20000000000000002d11460c80000000000000002d11060ae0000000000000002d10860940000000000000004d100607a0000000000000002d0fc605e0000000000000002d0f460440000000000000002d0f0602a0000000000000002d0e860100000000000000002d0e45ff60000000000000002d0dc5fdc0000000000000004d0d45fc20000000000000002d0d05fa80000000000000002d0c85f8e0000000000000002d0c45f740000000000000002d0bc5f5a0000000000000002d0b85f400000000000000002d0b05f260000000000000004d0a85f0c0000000000000002d0a45ef20000000000000002d09c5ed80000000000000002d0985ebe0000000000000002d0905ea40000000000000004d0885e8a0000000000000002d0845e700000000000000002d07c5e560000000000000002d0785e3c0000000000000002d0705e220000000000000004d0685e060000000000000002d0645dec0000000000000002d05c5dd20000000000000002d0585db80000000000000002d0505d9e0000000000000004d0485d840000000000000002d0445d6a0000000000000002d03c5d500000000000000002d0385d360000000000000002d0305d1c0000000000000002d0285d020000000000000002d0245ce80000000000000002d01c5cce0000000000000002d0185cb40,
  0x26e00697a402d310697800006978026da402d30c695c2000000000000002d30869540000000000000002d30469380000000000000002d2fc691e0000000000000002d2f869040000000000000002d2f068ea0000000000000002d2ec68d00000384806962404d2e468b600001a5800e11c02d2e0689a1000000000000002d2dc688c0000000000000002d2d868720000000000000002d2d068580000000000000002d2cc683e0000000000000002d2c468240000000000000002d2c068080000000000000002d2b867ee0000000000000002d2b467d40000000000000004d2ac67ba0000000000000002d2a867a00000000000000002d2a467860000000000000002d29c676c0000000000000002d29867500000000000000002d29067360000000000000002d28c671c0000000000000002d28467020000000000000002d28066e80000000000000002d27866ce0000000000000002d27466b20000000000000002d26c66980000000000000002d268667e0000000000000002d26066640000000000000002d25c664a0000000000000004d25466300000000000000002d25066160000000000000002d24865fa0000000000000002d24465e00000000000000004d23c65c60000000000000002d23865ac0000000000000004d23065920000000000000002d22c65780000000000000002d228655e0000000000000002d22065440000000000000004d21865280000000000000002d214650e0000000000000004d20c64f40000000000000002d20864da0000000000000004d20064c00000000000000002d1fc64a60000000000000002d1f8648c0000000000000002d1f064720000000000000004d1e864560000000000000002d1e4643c0000000000000004d1dc64220000000000000002d1d864080000000000000004d1d063ee0000000000000002d1cc63d40000000000000004d1c463ba0000000000000002d1c063a00000000000000004d1b863860000000000000002d1b4636a0000000000000002d1ac63500000000000000002d1a8633600003b380d182802d1a0631c0,
  0x2d47870140000000000000002d4746ffa0000000000000002d46c6fe00000000000000002d4686fc40000000000000004d4606faa0000000000000002d45c6f900000000000000002d4586f760000000000000002d4506f5a0000000000000002d44c6f400000000000000002d4486f260000000000000002d4406f0c0000000000000002d43c6ef00000000000000004d4346ed60000000000000002d4306ebc0000000000000002d42c6ea20000000000000002d4246e860000000000000002d4206e6c0000000000000002d41c6e520000000000000002d4146e380000000000000002d4106e1c0000000000000002d4086e020000000000000002d4046de80000000000000002d4006dce0000000000000002d3f86db20000000000000002d3f46d980000000000000004d3ec6d7e0000000000000002d3e86d640000000000000002d3e46d480000000000000002d3dc6d2e0000000000000002d3d86d140000000000000004d3d06cfa0000000000000002d3cc6cde0000000000000002d3c86cc40000000000000002d3c06caa0000000000000002d3bc6c900000000000000004d3b46c760000000000000002d3b06c5a0000000000000002d3ac6c400000000000000002d3a46c260000000000000002d3a06c0c0000000000000002d3986bf00000000000000002d3946bd60000000000000004d38c6bbc0000000000000002d3886ba20000000000000002d3846b880000000000000002d37c6b6c0000000000000002d3786b520000000000000004d3706b380000000000000002d36c6b1e0000000000000002d3686b040000000000000002d3606ae80000000000000002d35c6ace0000000000000002d3546ab40000000000000002d3506a9a0000000000000004d3486a800000000000000002d3446a640000000000000002d3406a4a0000000000000002d3386a300000000000000002d3346a160000000000000002d32c69fc0000000000000002d32869e00000000000000002d32069c60000000000000002d31c69ac0000000000000002d31869920,
  0x2d5c4768a0000000000000004d5bc76700000000000000002d5b876560000000000000002d5b4763a000038f806aba402d5b076200000356001c7a002d5a876061000000000000004d5a475f60000000000000002d5a075dc0000000000000002d59c75c20000000000000002d59875a60000000000000002d590758c0000000000000002d58c75720000000000000002d58875560000000000000002d580753c0000000000000002d57c75220000000000000002d57875060000000000000002d57074ec0000000000000002d56c74d20000000000000002d56874b60000000000000004d560749c0000000000000002d55c74820000000000000002d55874660000000000000004d550744c0000000000000002d54c74320000000000000002d54874160000000000000004d54073fc0000000000000002d53c73e20000000000000002d53873c60000000000000002d53473ac0000000000000002d52c73920000000000000002d52873780000000000000002d524735c0000000000000002d51c73420000000000000002d51873280000000000000002d514730c0000000000000002d50c72f20000000000000002d50872d80000000000000004d50072bc0000000000000002d4fc72a20000000000000002d4f872880000e3281a9a2c04d4f0726c0000353801c62002d4ec72521000000000000004d4e872440000000000000002d4e4722a0000000000000002d4e0720e0000000000000004d4d871f40000000000000002d4d471da0000000000000002d4d071c00000000000000002d4c871a40000000000000002d4c4718a0000000000000002d4c071700000000000000002d4b871540000000000000002d4b4713a0000000000000002d4b071200000000000000002d4a871060000000000000002d4a470ea0000000000000002d4a070d00000000000000002d49870b60000000000000002d494709a0000000000000004d48c70800000020001a89c02d48870660000351800402002d484704cf000000000000002d484704a0000000000000002d47c702e0,
  0x2d7047d240000000000000002d7007d0a0000000000000002d6f87cf00000000000000002d6f47cd40000000000000002d6f07cba0000000000000002d6ec7c9e0000000000000002d6e47c840000000000000002d6e07c680000000000000002d6dc7c4e0000000000000002d6d87c340000000000000002d6d07c180000000000000002d6cc7bfe0000000000000002d6c87be20000000000000002d6c47bc80000000000000002d6bc7bae0000000000000002d6b87b920000000000000002d6b47b780000000000000002d6b07b5c0000000000000002d6a87b420000000000000002d6a47b260000000000000002d6a07b0c0000000000000002d69c7af20000000000000002d6947ad60000000000000002d6907abc0000000000000002d68c7aa00000000000000002d6887a860000000000000002d6807a6c0000000000000002d67c7a500000000000000002d6787a360000000000000004d6707a1a0000000000000002d66c7a000000000000000002d66879e60000000000000002d66479ca0000000000000004d65c79b00000000000000002d65879960000000000000002d654797a0000000000000002d65079600000000000000002d64879440000000000000002d644792a0000000000000002d64079100000000000000004d63878f40000000000000002d63478da0000000000000002d63078be0000000000000002d62c78a40000000000000002d624788a0000000000000002d620786e0000000000000002d61c78540000000000000002d618783a0000000000000002d610781e0000000000000002d60c78040000000000000002d60877e80000000000000002d60077ce0000000000000002d5fc77b40000000000000002d5f87798000065783570b002d5f4777e0000d5c00195a802d5ec77649000000000000002d5ec77600000000000000002d5e877460000000000000004d5e0772a0000000000000002d5dc77100000000000000002d5d876f60000000000000002d5d476da0000000000000002d5cc76c00000000000000002d5c876a60,
  0x4d83483d00000000000000002d83083b60000000000000002d82c839a0000000000000002d82883800000000000000002d82483640000000000000002d820834a0000000000000002d818832e0000000000000002d81483140000000000000002d81082f80000000000000002d80c82de0000000000000002d80882c20000000000000004d80082a80000000000000002d7fc828c0000000000000002d7f882720000000000000002d7f482560000000000000002d7f0823c0000000000000004d7e882200000000000000002d7e482060000000000000002d7e081ea0000000000000002d7dc81d00000000000000002d7d881b40000000000000004d7d0819a0000000000000002d7cc817e0000000000000002d7c881640000000000000002d7c481480000000000000002d7c0812e0000000000000004d7b881120000000000000002d7b480f80000000000000002d7b080dc0000000000000002d7ac80c20000000000000002d7a880a60000000000000004d7a0808c0000000000000002d79c807000004f480d77a802d79880560000d77804f42802d794803a2000000000000002d79080320000000000000002d78c80160000000000000002d7887ffc0000000000000002d7847fe00000000000000002d7807fc60000000000000002d7787faa0000000000000002d7747f900000000000000002d7707f740000000000000002d76c7f5a0000000000000002d7647f3e0000000000000002d7607f240000000000000002d75c7f080000000000000002d7587eee0000000000000002d7547ed40000000000000002d74c7eb80000000000000002d7487e9e0000000000000002d7447e820000000000000002d7407e680000000000000002d7387e4c0000000000000002d7347e320000000000000002d7307e160000000000000002d72c7dfc0000000000000004d7247de20000000000000002d7207dc60000000000000002d71c7dac0000000000000002d7187d900000000000000002d7147d760000000000000002d70c7d5a0000000000000002d7087d400,
  0x2d95c8a7e0000000000000002d9548a620000000000000002d9508a46000073d80d942802d94c8a2c00001b2800e79c02d9488a101000000000000002d9448a020000000000000002d94089e60000000000000002d93c89cc0000000000000002d93889b00000000000000002d93489960000000000000002d930897a0000000000000002d92c89600000000000000002d92489440000000000000002d92089280000000000000002d91c890e0000000000000002d91888f20000000000000002d91488d80000000000000002d91088bc0000000000000002d90c88a20000000000000002d90488860000000000000002d900886a0000000000000002d8fc88500000000000000002d8f888340000000000000002d8f4881a0000000000000002d8f087fe0000000000000004d8e887e40000000000000002d8e487c80000000000000002d8e087ae0000000000000002d8dc87920000000000000002d8d887760000000000000002d8d4875c0000000000000002d8d087400000000000000002d8c887260000000000000002d8c4870a0000000000000002d8c086f00000000000000002d8bc86d40000000000000002d8b886ba0000000000000002d8b4869e000039c806c52404d8ac868400001b1800e71c02d8a886681000000000000002d8a8865a0000000000000004d8a0863e0000000000000002d89c86240000000000000002d89886080000000000000002d89485ee0000000000000002d89085d20000000000000002d88c85b80000000000000004d884859c0000000000000002d88085820000000000000002d87c85660000000000000002d878854a0000000000000002d87485300000000000000002d87085140000000000000004d86884fa0000000000000002d86484de0000000000000002d86084c40000000000000002d85c84a80000000000000002d858848e0000000000000002d85484720000000000000004d84c84580000000000000002d848843c0000000000000002d84484220000000000000002d84084060000000000000002d83c83ec0,
  0x2da74914c0000000000000002da7091300000000000000002da6c91160000000000000002da6890fa0000000000000002da6490de0000000000000002da6090c40000000000000002da5c90a80000000000000002da58908c0000000000000002da5490720000000000000002da5090560000000000000004da48903a0000000000000002da4490200000000000000002da4090040000000000000002da3c8fea0000000000000002da388fce0000000000000002da348fb20000000000000002da308f980000000000000002da2c8f7c0000000000000002da288f600000000000000002da248f460000000000000002da208f2a0000000000000004da188f100000000000000002da148ef40000000000000002da108ed80000000000000002da0c8ebe0000000000000002da088ea20000000000000002da048e860000000000000002da008e6c0000000000000002d9fc8e500000000000000002d9f88e360000000000000002d9f48e1a0000000000000002d9ec8dfe0000000000000002d9e88de40000000000000002d9e48dc80000000000000002d9e08dac0000000000000002d9dc8d920000000000000002d9d88d760000000000000002d9d48d5c0000000000000002d9d08d400000000000000004d9c88d240000000000000004d9c48d0a0000000000000002d9c08cee0000000000000002d9bc8cd40000000000000002d9b88cb80000000000000002d9b48c9c0000000000000002d9b08c820000000000000002d9ac8c660000000000000002d9a88c4c0000000000000004d9a08c300000000000000002d99c8c140000000000000002d9988bfa0000000000000002d9948bde0000000000000002d9908bc40000000000000002d98c8ba80000000000000002d9888b8c0000000000000002d9848b720000000000000004d97c8b560000000000000002d9788b3c0000000000000002d9748b200000000000000002d9708b040000000000000002d96c8aea0000000000000002d9688ace0000000000000002d9648ab40000000000000002d9608a980,
  0x2db8498160000000000000002db8097fa0000000000000002db7c97e00000000000000002db7897c40000000000000002db7497a80000000000000002db70978c0000000000000002db6c97720000000000000002db6897560000000000000004db60973a0000000000000004db5c97200000000000000002db5897040000000000000002db5496e80000000000000002db5096ce0000000000000002db4c96b20000000000000002db4896960000000000000002db44967a0000000000000002db4096600000000000000002db3c96440000000000000002db3896280000000000000002db34960e000074b80db0a802db3095f2000db0b074b6b802db2c95d61000000000000002db2895c80000000000000002db2495ac0000000000000002db2095920000000000000002db1c95760000000000000002db18955a0000000000000002db1495400000000000000002db1095240000000000000002db0c95080000000000000002db0894ec0000000000000002db0494d20000000000000002db0094b60000000000000002dafc949a0000000000000002daf894800000000000000004daf094640000000000000002daec94480000000000000002dae8942e0000000000000002dae494120000000000000002dae093f60000000000000002dadc93dc0000000000000002dad893c00000000000000002dad493a40000000000000002dad0938a0000000000000002dacc936e0000000000000002dac893520000000000000002dac493380000000000000002dac0931c0000000000000002dabc93000000000000000002dab892e60000000000000004dab092ca0000000000000002daac92ae0000000000000002daa892940000000000000002daa492780000000000000002daa0925c0000000000000002da9c92420000000000000002da9892260000000000000002da94920a0000000000000002da9091f00000000000000002da8c91d40000000000000002da8891b80000000000000002da84919e0000000000000004da7c91820000000000000004da7891680,
  0x2dc889ef60000000000000002dc849eda0000000000000002dc809ebe0000000000000002dc7c9ea20000000000000002dc789e880000000000000002dc749e6c0000000000000002dc709e500000000000000002dc6c9e340000000000000002dc689e1a0000000000000002dc649dfe0000000000000002dc609de20000000000000002dc5c9dc60000000000000002dc589daa0000000000000002dc549d900000000000000002dc509d740000000000000002dc4c9d580000000000000002dc489d3c0000000000000002dc449d220000000000000002dc409d060000000000000002dc3c9cea0000000000000002dc389cce0000000000000002dc349cb40000000000000002dc309c980000000000000002dc2c9c7c0000000000000002dc289c600000000000000002dc249c460000000000000002dc209c2a0000000000000002dc1c9c0e0000000000000002dc189bf20000000000000002dc149bd80000000000000002dc109bbc0000000000000002dc0c9ba00000000000000002dc089b840000000000000002dc049b6a0000000000000002dc009b4e0000000000000002dbfc9b320000000000000002dbf89b160000000000000002dbf49afc0000000000000002dbf09ae00000000000000002dbec9ac40000000000000002dbe89aa80000000000000002dbe49a8e0000000000000002dbe09a720000000000000002dbdc9a560000000000000004dbd49a3a0000000000000004dbd09a200000000000000004dbcc9a040000000000000002dbc899e80000000000000002dbc499ce0000000000000002dbc099b20000000000000002dbbc99960000000000000002dbb8997a0000000000000002dbb499600000000000000002dbb099440000000000000002dbac99280000000000000002dba8990c0000000000000002dba498f20000000000000002dba098d60000000000000002db9c98ba0000000000000002db9898a00000000000000002db9498840000000000000002db9098680000000000000002db8c984c0000000000000002db8898320,
  0x4dd80a5d00000000000000004dd7ca5b40000000000000002dd7ca59a0000000000000002dd78a57e0000000000000002dd74a5620000000000000002dd70a5460000000000000002dd6ca52a0000000000000002dd68a50e0000000000000002dd64a4f40000000000000002dd60a4d80000000000000002dd5ca4bc0000000000000002dd58a4a00000000000000002dd54a4840000000000000002dd50a4680000000000000002dd4ca44e0000000000000002dd48a4320000000000000002dd44a4160000000000000002dd40a3fa0000000000000002dd3ca3de0000000000000002dd38a3c20000000000000002dd34a3a80000000000000002dd30a38c0000000000000002dd2ca3700000000000000002dd28a3540000000000000002dd24a3380000000000000002dd20a31c0000000000000002dd1ca3020000000000000002dd18a2e60000000000000002dd14a2ca0000000000000002dd10a2ae0000000000000002dd0ca2920000000000000002dd08a2780000000000000002dd04a25c0000000000000002dd00a2400000000000000002dcfca2240000000000000002dcf8a2080000000000000002dcf4a1ec0000000000000004dcf0a1d20000000000000004dceca1b60000000000000004dce8a19a0000000000000004dce4a17e0000000000000004dce0a1620000000000000002dce0a1480000000000000002dcdca12c0000000000000002dcd8a1100000000000000002dcd4a0f4000075980dcc2802dcd0a0d800001b9800eb1c02dccca0be1000000000000002dcc8a0ae0000000000000002dcc4a0940000000000000002dcc0a0780000000000000002dcbca05c0000000000000002dcb8a0400000000000000002dcb4a0240000000000000002dcb0a00a0000000000000002dcac9fee0000000000000002dca89fd20000000000000002dca49fb60000000000000002dca09f9a0000000000000002dc9c9f800000000000000002dc989f640000000000000002dc949f480000000000000002dc909f2c0000000000000002dc8c9f100,
  0x2de74acb20000000000000002de70ac980000000000000002de6cac7c0000000000000002de68ac600000000000000002de64ac440000000000000002de60ac280000000000000002de5cac0c0000000000000002de58abf00000000000000002de54abd40000000000000002de50abb80000000000000002de4cab9c0000000000000002de48ab820000000000000002de44ab660000000000000004de40ab4a0000000000000002de40ab2e0000000000000002de3cab120000000000000002de38aaf60000000000000002de34aada0000000000000002de30aabe0000000000000002de2caaa20000000000000002de28aa880000000000000002de24aa6c0000000000000002de20aa500000000000000002de1caa340000000000000002de18aa180000000000000002de14a9fc0000000000000002de10a9e00000000000000002de0ca9c40000000000000002de08a9aa0000000000000004de04a98e0000000000000004de00a9720000000000000002de00a9560000000000000002ddfca93a000ec479bbbcbc02ddf8a91e0000377801d8a002ddf4a9021000000000000002ddf0a8f40000000000000002ddeca8d80000000000000002dde8a8bc0000000000000002dde4a8a00000000000000002dde0a8860000000000000004dddca86a0000000000000002dddca84e0000000000000002ddd8a8320000000000000002ddd4a8160000000000000002ddd0a7fa0000000000000002ddcca7de0000000000000002ddc8a7c40000000000000002ddc4a7a80000000000000002ddc0a78c0000000000000002ddbca7700000000000000002ddb8a7540000000000000002ddb4a7380000000000000002ddb0a71c0000000000000002ddaca7020000000000000002dda8a6e60000000000000002dda4a6ca0000000000000002dda0a6ae0000000000000002dd9ca6920000000000000002dd98a6760000000000000002dd94a65a0000000000000002dd90a6400000000000000002dd8ca6240000000000000002dd88a6080000000000000004dd84a5ec0,
  0x2df5cb3aa0000000000000002df58b38e0000000000000002df54b3720000000000000002df50b3560000000000000002df4cb33a0000000000000004df48b31e0000000000000002df48b3020000000000000002df44b2e60000000000000002df40b2ca0000000000000002df3cb2ae0000000000000002df38b2920000000000000002df34b2760000000000000002df30b25a0000000000000002df2cb23e0000000000000002df28b2220000000000000004df24b2060000000000000002df24b1ea0000000000000002df20b1ce0000000000000002df1cb1b40000000000000002df18b1980000000000000002df14b17c0000000000000002df10b1600000000000000002df0cb1440000000000000002df08b1280000000000000002df04b10c0000000000000002df00b0f00000000000000004defcb0d40000000000000002defcb0b80000000000000002def8b09c0000000000000002def4b0800000000000000002def0b0640000000000000002deecb0480000000000000002dee8b02e0000000000000002dee4b0120000000000000002dee0aff60000000000000002dedcafda0000000000000002ded8afbe0000000000000004ded4afa20000000000000002ded4af860000000000000002ded0af6a0000000000000002deccaf4e0000000000000002dec8af320000000000000002dec4af160000000000000002dec0aefa0000000000000002debcaee00000000000000002deb8aec40000000000000002deb4aea80000000000000002deb0ae8c0000000000000002deacae700000000000000004dea8ae540000000000000002dea8ae380000000000000002dea4ae1c0000000000000002dea0ae000000000000000002de9cade40000000000000002de98adc80000000000000002de94adae0000000000000002de90ad920000000000000002de8cad760000000000000002de88ad5a0000000000000002de84ad3e0000000000000002de80ad220000000000000002de7cad060000000000000002de78acea0000000000000004de74acce0,
  0x2e038ba820000000000000002e034ba660000000000000004e030ba4a0000000000000002e030ba2e0000000000000002e02cba120000000000000002e028b9f60000000000000002e024b9da0000000000000002e020b9be0000000000000002e01cb9a20000000000000002e018b9860000000000000002e018b96a0000000000000002e014b94e0000000000000002e010b9320000000000000002e00cb9160000000000000002e008b8fa0000000000000002e004b8de0000000000000002e000b8c20000000000000002dffcb8a60000000000000002dffcb88a0000000000000002dff8b86e0000000000000002dff4b8520000000000000002dff0b8360000000000000002dfecb81a0000000000000002dfe8b7fe000025280dfc2802dfe4b7e2000037f00094a002dfe0b7c66000000000000002dfe0b7c20000000000000002dfdcb7a60000000000000002dfdcb78a0000000000000002dfd8b76e0000000000000002dfd4b7520000000000000002dfd0b7360000000000000002dfccb71a0000000000000002dfc8b6fe0000000000000002dfc4b6e20000000000000002dfc0b6c60000000000000004dfbcb6aa0000000000000002dfbcb68e0000000000000002dfb8b6720000000000000002dfb4b6560000000000000002dfb0b63a0000000000000002dfacb61e0000000000000002dfa8b6020000000000000002dfa4b5e60000077000df9802dfa0b5ca000037e001dba004df9cb5ae1000000000000002df9cb5a00000000000000002df98b5840000000000000002df94b5680000000000000002df90b54c0000000000000004df8cb5300000000000000002df8cb5140000000000000002df88b4f80000000000000002df84b4dc0000000000000002df80b4c00000000000000002df7cb4a40000000000000002df78b4880000000000000002df74b46c0000000000000002df70b4500000000000000002df6cb4340000000000000002df6cb4180000000000000002df68b3fc0000000000000002df64b3e00000000000000002df60b3c40,
  0x2e114c1860000000000000002e110c16a0000000000000002e10cc14e0000000000000002e108c1320000000000000002e104c1160000000000000002e104c0fa0000000000000002e100c0de0000000000000002e0fcc0c20000000000000002e0f8c0a60000000000000002e0f4c08a0000000000000002e0f0c06e0000000000000002e0f0c0520000000000000002e0ecc0360000000000000002e0e8c01a0000000000000002e0e4bffe0000000000000002e0e0bfe00000000000000002e0dcbfc40000000000000004e0d8bfa80000000000000002e0d8bf8c0000000000000002e0d4bf700000000000000002e0d0bf540000000000000002e0ccbf380000000000000002e0c8bf1c0000000000000002e0c4bf000000000000000002e0c4bee40000000000000002e0c0bec80000000000000002e0bcbeac0000000000000002e0b8be900000000000000002e0b4be740000000000000002e0b0be580000000000000004e0acbe3c0000000000000002e0acbe200000000000000002e0a8be040000000000000002e0a4bde80000000000000002e0a0bdcc0000000000000002e09cbdb00000000000000002e098bd940000000000000004e094bd780000000000000002e094bd5a0000000000000002e090bd3e0000000000000002e08cbd220000000000000002e088bd060000000000000002e084bcea0000000000000002e080bcce0000000000000004e07cbcb20000000000000002e07cbc960000000000000002e078bc7a0000000000000002e074bc5e0000000000000002e070bc420000000000000002e06cbc260000000000000002e068bc0a0000000000000004e064bbee0000000000000002e064bbd20000000000000002e060bbb60000000000000002e05cbb9a0000000000000002e058bb7e0000000000000002e054bb620000000000000002e050bb460000000000000002e04cbb2a0000000000000002e04cbb0e0000000000000002e048baf20000000000000002e044bad60000000000000002e040baba0000000000000002e03cba9e0,
  0x2e1e4c8780000000000000002e1e0c85c0000000000000002e1dcc8400000000000000002e1d8c8220000000000000002e1d8c8060000000000000002e1d4c7ea0000000000000002e1d0c7ce0000000000000002e1ccc7b20000000000000002e1c8c7960000000000000002e1c8c77a0000000000000002e1c4c75e0000000000000002e1c0c7420000000000000002e1bcc7240000000000000002e1b8c7080000000000000002e1b4c6ec0000000000000002e1b4c6d00000000000000002e1b0c6b40000078000e19802e1acc6980000e190077fa802e1a8c67c1000000000000002e1a8c66c0000000000000002e1a4c6500000000000000002e1a0c6340000000000000002e19cc6180000000000000002e198c5fc0000000000000002e198c5e00000000000000002e194c5c40000000000000002e190c5a80000000000000002e18cc58c0000000000000002e188c5700000000000000004e184c5520000000000000002e184c5360000000000000002e180c51a0000000000000002e17cc4fe0000000000000002e178c4e20000000000000002e174c4c60000000000000002e174c4aa0000000000000002e170c48e0000000000000002e16cc4720000000000000002e168c4560000000000000002e164c43a0000000000000002e160c41c0000000000000002e160c4000000000000000002e15cc3e40000000000000002e158c3c80000000000000002e154c3ac0000000000000002e150c3900000000000000002e14cc3740000000000000002e14cc3580000000000000002e148c33c0000000000000002e144c3200000000000000002e140c3040000000000000002e13cc2e80000000000000004e138c2cc0000000000000002e138c2ae0000000000000002e134c2920000000000000002e130c2760000000000000002e12cc25a0000000000000002e128c23e0000000000000002e124c22200000ef801c21c02e124c2060000e110077ba802e120c1ea1000000000000002e11cc1da0000000000000002e118c1be0000000000000002e118c1a20,
  0x2e2b0cf8a0000000000000002e2accf6c0000000000000004e2a8cf500000000000000002e2a8cf340000000000000002e2a4cf180000000000000002e2a0cefc0000000000000002e29ccee00000000000000004e298cec20000000000000002e298cea60000000000000002e294ce8a0000000000000002e290ce6e0000000000000002e28cce520000000000000002e28cce360000000000000002e288ce1a0000000000000002e284cdfc0000000000000002e280cde00000000000000002e27ccdc40000000000000002e27ccda80000000000000002e278cd8c0000000000000002e274cd700000000000000002e270cd540000000000000002e26ccd360000000000000002e26ccd1a0000000000000002e268ccfe0000000000000002e264cce20000000000000002e260ccc60000000000000004e25cccaa0000000000000002e25ccc8c0000000000000002e258cc700000000000000002e254cc540000000000000002e250cc380000000000000004e24ccc1c0000000000000002e24ccc000000000000000002e248cbe40000000000000002e244cbc80000000000000002e240cbaa0000000000000002e23ccb8e0000000000000002e23ccb720000000000000002e238cb560000000000000002e234cb3a0000000000000002e230cb1e0000000000000004e22ccb020000000000000002e22ccae40000000000000002e228cac80000000000000002e224caac0000000000000002e220ca900000000000000002e21cca740000000000000002e21cca580000000000000002e218ca3c0000000000000002e214ca200000000000000002e210ca020000000000000002e20cc9e60000000000000002e20cc9ca0000000000000002e208c9ae0000000000000002e204c9920000000000000002e200c9760000000000000002e1fcc95a0000000000000002e1fcc93e0000000000000002e1f8c9200000000000000002e1f4c9040000000000000002e1f0c8e80000000000000002e1ecc8cc0000000000000004e1e8c8b00000000000000002e1e8c8940,
  0x2e374d6860000000000000002e370d66a0000000000000004e36cd64e0000000000000002e36cd6320000000000000002e368d6140000000000000002e364d5f80000000000000002e360d5dc0000000000000002e360d5c00000000000000002e35cd5a40000000000000002e358d5860000000000000002e354d56a0000000000000002e354d54e0000000000000002e350d5320000000000000002e34cd5160000000000000002e348d4f80000000000000004e344d4dc0000000000000002e344d4c00000000000000002e340d4a40000000000000002e33cd4880000000000000002e338d46a0000000000000002e338d44e0000000000000002e334d4320000000000000002e330d4160000000000000002e32cd3fa0000000000000004e328d3dc0000000000000002e328d3c00000000000000002e324d3a40000000000000002e320d3880000000000000004e31cd36c0000000000000002e31cd34e0000000000000002e318d3320000000000000002e314d3160000000000000002e310d2fa0000000000000002e310d2de0000000000000002e30cd2c20000000000000002e308d2a40000000000000002e304d2880000000000000002e300d26c0000000000000002e300d2500000000000000002e2fcd2340000000000000002e2f8d2160000000000000002e2f4d1fa0000020001c59c02e2f4d1de0001c59802002c02e2f0d1c30000000000000002e2f0d1c00000000000000002e2ecd1a40000000000000002e2e8d1880000000000000002e2e4d16a0000000000000002e2e4d14e0000000000000002e2e0d1320000000000000002e2dcd1160000000000000002e2d8d0fa0000000000000004e2d4d0de0000000000000002e2d4d0c00000000000000002e2d0d0a40000000000000002e2ccd0880000000000000002e2c8d06c0000000000000002e2c8d0500000000000000002e2c4d0340000000000000002e2c0d0160000000000000002e2bccffa0000000000000002e2b8cfde0000000000000002e2b8cfc20000000000000002e2b4cfa60,
  0x2e430dd860000000000000002e430dd6a0000000000000002e42cdd4c0000000000000002e428dd300000000000000002e424dd140000000000000002e424dcf80000000000000002e420dcda0000000000000002e41cdcbe0000000000000002e418dca20000000000000002e418dc860000f2801c80ac02e414dc680000e4080793a802e410dc4c1000000000000002e410dc3e0000000000000002e40cdc200000000000000002e408dc040000000000000002e408dbe80000000000000002e404dbcc0000000000000002e400dbae0000000000000002e3fcdb920000000000000002e3fcdb760000000000000002e3f8db5a0000000000000002e3f4db3c0000000000000002e3f0db200000000000000002e3f0db040000000000000002e3ecdae80000000000000002e3e8daca0000000000000002e3e4daae0000000000000002e3e4da920000000000000002e3e0da760000000000000002e3dcda580000000000000002e3d8da3c0000000000000002e3d8da200000000000000002e3d4da040000000000000002e3d0d9e60000000000000002e3ccd9ca0000000000000002e3ccd9ae0000000000000002e3c8d9920000000000000002e3c4d9740000000000000002e3c0d9580000000000000002e3c0d93c0000000000000002e3bcd9200000000000000002e3b8d9020000000000000002e3b4d8e60000000000000004e3b0d8ca0000000000000002e3b0d8ae0000000000000002e3acd8920000000000000002e3a8d8740000000000000002e3a4d8580000000000000002e3a4d83c0000000000000002e3a0d8200000000000000002e39cd8020000000000000002e398d7e60000000000000002e398d7ca0000000000000002e394d7ae0000000000000002e390d7900000000000000002e38cd7740000000000000002e38cd7580000000000000002e388d73c00014d6838e0b002e384d7200001c7080a6b2c02e380d7022000000000000002e380d6f80000000000000002e37cd6dc0000000000000002e37cd6c00000000000000002e378d6a40,
  0x2e4ece49c0000000000000002e4e8e4800000000000000004e4e4e4640000000000000002e4e4e4460000000000000002e4e0e42a0000000000000002e4dce40e0000000000000002e4dce3f20000000000000002e4d8e3d40000000000000002e4d4e3b80000000000000002e4d0e39c0000000000000002e4d0e37e0000000000000002e4cce3620000000000000002e4c8e3460000000000000004e4c4e3280000000000000002e4c4e30c0000000000000002e4c0e2f00000000000000002e4bce2d40000000000000002e4bce2b60000000000000002e4b8e29a0000000000000002e4b4e27e0000000000000002e4b0e2600000000000000002e4b0e2440000000000000002e4ace2280000000000000002e4a8e20c0000000000000004e4a4e1ee0000000000000002e4a4e1d20000000000000002e4a0e1b60000000000000002e49ce1980000000000000002e49ce17c0000000000000002e498e1600000000000000002e494e1420000000000000002e490e1260000000000000002e490e10a0000000000000002e48ce0ee0000000000000002e488e0d00000079800e49802e484e0b40000724003cba402e484e0981000000000000002e480e0880000000000000002e480e06c0000000000000002e47ce0500000000000000002e478e0320000000000000002e474e0160000000000000002e474dffa0000000000000002e470dfde0000000000000002e46cdfc00000000000000002e468dfa40000000000000002e468df880000000000000002e464df6a0000000000000002e460df4e0000000000000002e460df320000000000000002e45cdf160000000000000002e458def80000000000000002e454dedc0000000000000002e454dec00000000000000002e450dea40000000000000002e44cde860000000000000002e448de6a0000000000000002e448de4e0000000000000002e444de300000000000000002e440de140000000000000002e43cddf80000000000000002e43cdddc0000000000000002e438ddbe0000000000000002e434dda20,
  0x2e5a0ebba0000000000000004e59ceb9c0000000000000002e59ceb800000000000000002e598eb620000000000000002e594eb460000000000000002e594eb2a0000000000000002e590eb0c0000000000000002e58ceaf00000000000000002e58cead40000000000000002e588eab60000000000000002e584ea9a0000000000000002e580ea7e0000000000000002e580ea600000000000000002e57cea4400003d00072ba402e578ea28000395c01e7cb002e578ea0a1000000000000002e574e9fc0000000000000004e570e9de0000000000000002e570e9c20000000000000002e56ce9a60000000000000002e568e9880000000000000002e568e96c0000000000000002e564e9500000000000000002e560e9320000000000000002e560e9160000000000000002e55ce8fa0000000000000002e558e8dc0000000000000002e554e8c00000000000000002e554e8a40000000000000002e550e8860000000000000002e54ce86a0000000000000002e54ce84e0000000000000002e548e8300000000000000002e544e8140000000000000004e540e7f80000000000000002e540e7da0000000000000002e53ce7be0000000000000002e538e7a20000000000000002e538e7840000000000000002e534e7680000000000000002e530e74c0000000000000002e52ce72e0000000000000002e52ce7120000000000000002e528e6f60000000000000002e524e6da0000000000000002e524e6bc0000000000000002e520e6a00000000000000002e51ce6840000000000000002e518e6660000000000000002e518e64a0000000000000002e514e62e0000000000000002e510e6100000000000000002e510e5f40000000000000002e50ce5d80000000000000002e508e5ba0000000000000002e504e59e0000000000000002e504e5820000000000000002e500e5640000000000000002e4fce5480000000000000002e4fce52c0000000000000002e4f8e5100000000000000002e4f4e4f20000000000000002e4f0e4d60000000000000002e4f0e4ba0,
  0x2e650f2dc0000000000000002e650f2be0000000000000002e64cf2a20000000000000002e648f2840000000000000004e644f2680000000000000002e644f24c0000000000000002e640f22e0000000000000002e63cf2120000000000000002e63cf1f40000000000000002e638f1d80000000000000002e634f1bc0000000000000002e634f19e0000000000000002e630f1820000000000000002e62cf1640000000000000002e62cf1480000000000000002e628f12c0000000000000002e624f10e0000000000000002e624f0f20000000000000002e620f0d60000000000000002e61cf0b80000000000000004e618f09c0000000000000002e618f07e0000000000000002e614f0620000000000000002e610f0460000000000000002e610f0280000000000000002e60cf00c0000000000000002e608eff00000000000000002e608efd20000000000000002e604efb60000000000000002e600ef980000000000000002e600ef7c0000000000000002e5fcef600000000000000002e5f8ef420000000000000004e5f4ef2600003d18072f2402e5f4ef0a0001cbd00f45ac02e5f0eeec1000000000000002e5f0eede0000000000000002e5eceec00000000000000002e5e8eea40000000000000002e5e8ee860000000000000002e5e4ee6a0000000000000002e5e0ee4e0000000000000002e5e0ee300000000000000002e5dcee140000000000000002e5d8edf80000000000000004e5d4edda0000000000000002e5d4edbe0000000000000002e5d0eda20000000000000002e5cced840000000000000002e5cced680000000000000002e5c8ed4a0000000000000002e5c4ed2e0000000000000002e5c4ed120000000000000002e5c0ecf40000000000000002e5bcecd80000000000000004e5b8ecbc0000000000000002e5b8ec9e0000000000000002e5b4ec820000000000000002e5b0ec660000000000000002e5b0ec480000000000000002e5acec2c0000000000000002e5a8ec100000000000000002e5a8ebf20000000000000002e5a4ebd60,
  0x2e6fcfa100000000000000002e6fcf9f20000000000000002e6f8f9d60000000000000002e6f4f9ba0000000000000002e6f4f99c0000000000000002e6f0f9800000000000000002e6ecf9620000000000000002e6ecf9460000000000000002e6e8f9280000000000000002e6e4f90c0000000000000002e6e4f8f00000000000000002e6e0f8d20000000000000002e6dcf8b60000000000000002e6dcf8980000000000000002e6d8f87c0000000000000002e6d4f85e0000000000000002e6d4f8420000000000000002e6d0f8260000000000000002e6ccf8080000000000000002e6ccf7ec0000000000000002e6c8f7ce0000000000000002e6c4f7b20000000000000002e6c4f7960000000000000002e6c0f7780000000000000002e6bcf75c0000000000000002e6bcf73e0000000000000002e6b8f7220000000000000002e6b4f7040000000000000002e6b4f6e80000000000000002e6b0f6cc0000000000000002e6acf6ae0000000000000002e6acf6920000000000000002e6a8f6740000000000000002e6a4f6580000000000000002e6a4f63c0000000000000002e6a0f61e0000000000000002e69cf6020000000000000002e69cf5e40000000000000002e698f5c80000000000000002e694f5ac0000000000000002e694f58e0000000000000002e690f5720000000000000002e68cf5540000000000000002e68cf5380000000000000002e688f51a0000000000000002e684f4fe0000000000000004e680f4e20000000000000002e680f4c40000000000000002e67cf4a80000000000000002e678f48a0000000000000002e678f46e0000000000000002e674f4520000000000000002e670f4340000000000000002e670f4180000000000000002e66cf3fa0000000000000002e668f3de0000000000000002e668f3c20000000000000002e664f3a40000000000000002e660f3880000000000000002e660f36a0000000000000002e65cf34e0000000000000002e658f3320000000000000002e658f3140000000000000002e654f2f80,
  0x4e7a5014a0000000000000002e7a5012c0000000000000002e7a101100000000000000002e7a100f20000000000000002e79d00d60000000000000002e79900b80000000000000002e799009c0000000000000002e79500800000000000000002e79100620000000000000002e79100460000000000000002e78d00280000000000000002e789000c0000000000000002e788ffee0000000000000002e784ffd20000000000000002e780ffb40000000000000002e780ff980000000000000002e77cff7a0000000000000002e778ff5e0000000000000002e778ff400000000000000002e774ff240000000000000002e770ff060000000000000002e770feea0000000000000002e76cfece0000000000000004e768feb00000000000000002e768fe940000000000000002e764fe760000000000000002e764fe5a0000000000000002e760fe3c0000000000000002e75cfe200000000000000002e75cfe020000000000000002e758fde60000000000000002e754fdc80000000000000002e754fdac0000000000000002e750fd900000000000000002e74cfd720000000000000002e74cfd560000000000000002e748fd380000000000000002e744fd1c0000000000000002e744fcfe0000000000000002e740fce20000000000000002e73cfcc40000000000000002e73cfca80000000000000002e738fc8a0000000000000002e734fc6e0000000000000002e734fc520000000000000002e730fc340000000000000002e72cfc180000000000000002e72cfbfa0000000000000002e728fbde0000000000000002e724fbc00000000000000002e724fba40000000000000002e720fb880000000000000002e71cfb6a0000000000000002e71cfb4e0000000000000002e718fb300000000000000002e714fb140000000000000002e714faf60000000000000002e710fada0000000000000002e70cfabc0000000000000002e70cfaa00000000000000002e708fa840000000000000002e704fa660000000000000002e704fa4a0000000000000002e700fa2c0,
  0x2e84d08880000000000000002e849086c0000000000000002e845084e0000000000000002e84508320000000000000002e84108140000000000000002e83d07f80000000000000002e83d07da0000000000000002e83907be0000000000000002e83507a00000000000000002e83507840000000000000002e83107660000000000000002e831074a0000000000000002e82d072c0000000000000002e82907100000000000000002e82906f20000000000000002e82506d60000000000000002e82106b80000000000000002e821069c0000000000000002e81d067e0000000000000004e81906620000000000000002e81906440000000000000002e81506280000000000000002e815060a0000000000000002e81105ee0000000000000002e80d05d00000000000000002e80d05b40000000000000002e80905960000000000000002e805057a0000000000000002e805055c0000000000000002e80105400000000000000002e7fd05220000000000000002e7fd05060000000000000002e7f904e80000000000000002e7f904cc0000000000000002e7f504ae0000000000000002e7f104920000000000000002e7f104740000000000000002e7ed04580000000000000002e7e9043a0000000000000002e7e9041e0000000000000002e7e504000000000000000002e7e103e40000000000000002e7e103c60000000000000002e7dd03aa0000000000000002e7d9038c0000000000000002e7d903700000000000000002e7d503520000000000000004e7d103360000000000000002e7d103180000000000000002e7cd02fc0000000000000002e7cd02de0000000000000002e7c902c20000000000000002e7c502a60000000000000002e7c502880000000000000002e7c1026c0000000000000002e7bd024e0000000000000002e7bd02320000000000000002e7b902140000000000000002e7b501f80000000000000002e7b501da0000000000000002e7b101be0000000000000002e7ad01a00000000000000002e7ad01840000000000000002e7a901660,
  0x2e8e90fc00000000000000002e8e90fa20000000000000002e8e50f840000000000000002e8e10f680000000000000002e8e10f4a0000000000000002e8dd0f2e0000000000000002e8dd0f100000000000000002e8d90ef40000000000000002e8d50ed60000000000000002e8d50eba0000000000000002e8d10e9c0000000000000004e8cd0e800000000000000002e8cd0e620000000000000002e8c90e440000000000000002e8c90e280000000000000002e8c50e0a0000000000000002e8c10dee0000000000000002e8c10dd00000000000000002e8bd0db40000000000000004e8b90d960000000000000002e8b90d7a0000000000000002e8b50d5c0000000000000002e8b50d400000000000000002e8b10d220001ee283a253002e8ad0d060000e89807b8a802e8ad0ce81000000000000002e8a90cd80000000000000002e8a90cbc0000000000000002e8a50c9e0000000000000002e8a50c820000000000000002e8a10c640000000000000002e89d0c480000000000000002e89d0c2a0000000000000002e8990c0e0000000000000002e8950bf00000000000000002e8950bd20000000000000002e8910bb60000000000000002e8910b980000000000000002e88d0b7c0000000000000002e8890b5e0000000000000002e8890b420000000000000002e8850b240000000000000002e8810b080000000000000002e8810aea0000000000000002e87d0ace0000000000000002e87d0ab00000000000000002e8790a940000000000000002e8750a760000000000000002e8750a5a0000000000000002e8710a3c0000000000000002e86d0a200000000000000002e86d0a020000000000000002e86909e60000000000000004e86509c80000000000000002e86509aa0000000000000002e861098e0000000000000002e86109700000000000000002e85d09540000000000000002e85909360000000000000002e859091a0000000000000002e85508fc0000000000000002e85108e00000000000000002e85108c20000000000000002e84d08a60,
  0x2e98517080000000000000002e98516ea0000000000000002e98116ce0000000000000002e98116b00000000000000002e97d16940000000000000002e97916760000000000000002e97916580000000000000002e975163c0000000000000004e971161e0000000000000002e97116020000000000000002e96d15e40000000000000002e96d15c80000000000000002e96915aa0000000000000004e965158c0000000000000002e96515700000000000000002e96115520000000000000002e96115360000000000000002e95d15180000000000000002e95914fa0000000000000002e95914de0000000000000002e95514c00000000000000002e95514a40000000000000002e95114860000000000000002e94d146a0000000000000002e94d144c0000000000000002e949142e0000000000000002e94914120000000000000002e94513f40000000000000002e94113d80000000000000002e94113ba0000000000000002e93d139e0000000000000002e93d13800000000000000002e93913620000000000000002e93513460000000000000002e93513280000000000000002e931130c0000000000000004e92d12ee0000000000000002e92d12d20000000000000002e92912b40000000000000002e92912960000000000000002e925127a0000000000000002e921125c0000000000000002e92112400000000000000002e91d12220000000000000002e91d12060000000000000002e91911e80000000000000002e91511cc0000000000000002e91511ae0000000000000002e91111900000000000000002e91111740000000000000002e90d11560000000000000002e909113a0000000000000002e909111c0000000000000002e90511000000000000000002e90110e20000000000000002e90110c60000000000000002e8fd10a80000000000000002e8fd108a0000000000000002e8f9106e0000000000000002e8f510500000000000000002e8f510340000000000000002e8f110160000000000000002e8f10ffa0000000000000002e8ed0fdc0,
  0x2ea1d1e400000000000000002ea1d1e240000000000000002ea191e060000000000000002ea151dea0000000000000002ea151dcc0000000000000002ea111dae0000000000000002ea111d920000000000000002ea0d1d740000000000000002ea091d560000000000000002ea091d3a0000000000000002ea051d1c0000000000000002ea051d000000000000000002ea011ce20000000000000002e9fd1cc40000000000000002e9fd1ca80000000000000002e9f91c8a0000000000000002e9f91c6c0000000000000002e9f51c500000000000000002e9f11c320000000000000002e9f11c160000000000000002e9ed1bf80000000000000002e9ed1bda0000000000000002e9e91bbe0000000000000004e9e51ba00000000000000002e9e51b840000000000000002e9e11b660000000000000002e9e11b480000000000000002e9dd1b2c0000000000000004e9d91b0e0000000000000002e9d91af00000000000000002e9d51ad40000000000000002e9d51ab60000000000000002e9d11a9a0000000000000002e9d11a7c0000000000000002e9cd1a5e0000000000000002e9c91a420000000000000002e9c91a240000000000000002e9c51a080000000000000002e9c519ea0000000000000002e9c119cc0000000000000002e9bd19b00000000000000002e9bd19920000000000000002e9b919760000000000000002e9b919580000000000000002e9b5193a0000000000000002e9b1191e0000000000000002e9b11900000041680e99a802e9ad18e40003a6701059b002e9ad18c63000000000000002e9a918be0000000000000002e9a918a00000000000000002e9a518840000000000000002e9a518660000000000000002e9a118480000000000000002e99d182c0000000000000002e99d180e0000000000000002e99917f20000000000000002e99917d40000000000000002e99517b80000000000000002e991179a0000000000000002e991177c0000000000000002e98d17600000000000000002e98d17420000000000000002e98917260,
  0x2eab125820000000000000004eaad25640000000000000002eaad25460000000000000002eaa9252a0000000000000002eaa9250c0000000000000002eaa524ee0000000000000002eaa524d20000000000000002eaa124b40000000000000002ea9d24960000000000000002ea9d247a0000000000000002ea99245c0000000000000002ea99243e0000000000000002ea9524220000000000000002ea95240400000ab801d51c02ea9123e60000ea80055ba802ea8d23ca2000000000000002ea8d23be0000000000000002ea8d23a20000000000000002ea8923840000000000000002ea8523660000000000000002ea85234a0000000000000002ea81232c0000000000000002ea81230e0000000000000002ea7d22f20000000000000002ea7d22d40000000000000002ea7922b60000000000000002ea75229a0000000000000002ea75227c0000000000000002ea7122600000000000000002ea7122420000000000000002ea6d22240000000000000004ea6922080000000000000002ea6921ea0000000000000002ea6521cc0000000000000002ea6521b00000000000000002ea6121920000000000000002ea6121740000000000000002ea5d21580000000000000002ea59213a0000000000000002ea59211c0000000000000002ea5521000000000000000002ea5520e20000000000000002ea5120c40000000000000002ea4d20a80000000000000002ea4d208a0000000000000002ea49206e0000000000000002ea4920500000000000000002ea4520320000000000000002ea4520160000000000000002ea411ff80000000000000002ea3d1fda0000000000000002ea3d1fbe0000000000000002ea391fa00000000000000002ea391f820000000000000002ea351f660000000000000002ea311f480000000000000002ea311f2c0000000000000002ea2d1f0e0000000000000002ea2d1ef00000000000000002ea291ed40000000000000002ea251eb60000000000000002ea251e980000000000000002ea211e7c0000000000000002ea211e5e0,
  0x2eb412cb40000000000000002eb3d2c960000000000000002eb3d2c780000000000000002eb392c5a0000000000000002eb392c3e0000000000000002eb352c2000001f3803aca002eb312c020000759003e6a402eb312be61000000000000002eb312bd60000000000000002eb2d2bb80000000000000002eb292b9a0000000000000002eb292b7e0000000000000002eb252b600000000000000002eb252b420000000000000002eb212b260000000000000002eb212b080000000000000002eb1d2aea0000000000000004eb192ace0000000000000002eb192ab00000000000000002eb152a920000000000000002eb152a760000000000000002eb112a580000000000000002eb112a3a0000000000000002eb0d2a1c0000000000000002eb0d2a000000000000000002eb0929e20000000000000002eb0529c40000000000000002eb0529a80000000000000002eb01298a0000000000000002eb01296c0000000000000002eafd29500000000000000002eafd29320000000000000002eaf929140000000000000002eaf528f80000000000000002eaf528da0000000000000002eaf128bc000167587570b402eaf128a00000eae002cea802eaed28825000000000000002eaed287c0000000000000002eae9285e0000000000000002eae928420000000000000002eae528240000000000000002eae528060000000000000002eae127ea0000000000000002eae127cc0000000000000002eadd27ae0000000000000002ead927920000000000000002ead927740000000000000002ead527560000000000000002ead5273a0000000000000002ead1271c0000000000000002ead126fe0000000000000002eacd26e20000000000000002eac926c40000000000000002eac926a60000000000000002eac5268a0000000000000002eac5266c0000000000000002eac1264e0000000000000002eac126320000000000000002eabd26140000000000000002eab925f60000000000000002eab925da0000000000000002eab525bc0000000000000002eab5259e0,
  0x2ebd1340e0000000000000002ebcd33f20000000000000002ebc933d40000000000000002ebc933b60000000000000002ebc533980000000000000002ebc5337c0000000000000002ebc1335e0000000000000002ebc133400000000000000002ebbd33220000000000000002ebbd33060000000000000002ebb932e80000000000000002ebb532ca0000000000000002ebb532ae0000000000000002ebb132900000000000000002ebb132720000000000000002ebad32540000000000000002ebad32380000000000000002eba9321a0000000000000002eba931fc0000000000000002eba531e00000000000000004eba131c20000000000000002eba131a40000000000000002eb9d31860000000000000002eb9d316a0000000000000002eb99314c0000000000000002eb99312e0000000000000002eb9531100000000000000002eb9530f40000000000000002eb9130d60000000000000002eb8d30b80000000000000002eb8d309c0000000000000002eb89307e0000000000000002eb8930600000000000000002eb8530420000000000000002eb8530260000000000000002eb8130080000000000000002eb812fea0000000000000002eb7d2fce0000000000000002eb792fb00000000000000002eb792f920000000000000002eb752f740000000000000002eb752f580000000000000002eb712f3a0000000000000002eb712f1c0000000000000002eb6d2f000000000000000002eb6d2ee20000000000000002eb692ec40000000000000002eb652ea60000000000000002eb652e8a0000000000000002eb612e6c0000000000000002eb612e4e0000000000000002eb5d2e320000000000000002eb5d2e140000000000000002eb592df60000000000000004eb552dda0000000000000002eb552dbc0000000000000002eb512d9e0000000000000002eb512d800000000000000002eb4d2d640000000000000002eb4d2d460000000000000002eb492d280000000000000002eb492d0c0000000000000002eb452cee0000000000000002eb412cd00,
  0x2ec593b620000000000000002ec593b440000000000000002ec553b260000000000000002ec553b080000000000000002ec513aec0000000000000002ec513ace0000000000000002ec4d3ab00000000000000002ec493a920000000000000002ec493a740000000000000002ec453a580000000000000002ec453a3a0000000000000002ec413a1c0000000000000002ec4139fe0000000000000002ec3d39e20000000000000002ec3d39c40000000000000002ec3939a60000000000000002ec3939880000000000000002ec35396c0000000000000004ec31394e0000000000000002ec3139300000000000000002ec2d39120000000000000002ec2d38f60000000000000002ec2938d80000000000000002ec2938ba0000000000000002ec25389c0000000000000002ec2538800000000000000002ec2138620000000000000002ec2138440000000000000002ec1d38260000000000000004ec1938080000000000000002ec1937ec0000000000000002ec1537ce0000000000000002ec1537b00000000000000002ec1137920000000000000002ec1137760000000000000002ec0d37580000000000000002ec0d373a0000000000000002ec09371c0000000000000002ec0937000000000000000002ec0536e20000000000000004ec0136c40000000000000002ec0136a60000000000000002ebfd368a0000000000000002ebfd366c00007d400ebea802ebf9364e000075f803e9a402ebf936301000000000000002ebf536220000000000000002ebf536040000000000000002ebf135e60000000000000002ebf135c80000000000000002ebed35ac0000000000000002ebed358e0000000000000002ebe935700000000000000002ebe935520000000000000002ebe535360000000000000004ebe135180000000000000002ebe134fa0000000000000002ebdd34dc0000000000000002ebdd34c00000000000000002ebd934a20000000000000002ebd934840000000000000002ebd534680000000000000002ebd5344a0000000000000002ebd1342c0,
  0x2ece1429e0000000000000002ecdd42800000000000000002ecdd42620000000000000002ecd942440000000000000002ecd942280000000000000002ecd5420a0000000000000002ecd541ec0000000000000002ecd141ce0000000000000004eccd41b00000000000000002eccd41940000000000000002ecc941760006570bb2fec002ecc941580001d980032bac02ecc5413aa000000000000002ecc541380000000000000002ecc5411a0000000000000002ecc140fc0000000000000002ecc140de0000000000000002ecbd40c00000000000000002ecbd40a40000000000000002ecb940860000000000000002ecb940680000000000000002ecb5404a0000000000000002ecb5402c0000000000000002ecb140100000000000000004ecad3ff20000000000000002ecad3fd40000000000000002eca93fb60000000000000002eca93f980000000000000002eca53f7c0000000000000002eca53f5e0000000000000002eca13f400000000000000002eca13f220000000000000002ec9d3f040000000000000002ec9d3ee80000000000000002ec993eca0000000000000002ec993eac0000000000000002ec953e8e0000000000000002ec953e720000000000000002ec913e540000000000000002ec8d3e360000000000000002ec8d3e180000000000000002ec893dfa0000000000000002ec893dde0000000000000002ec853dc00000000000000002ec853da20000000000000002ec813d840000000000000002ec813d680000000000000002ec7d3d4a0000000000000002ec7d3d2c0000000000000002ec793d0e0000000000000002ec793cf00000000000000002ec753cd40000000000000004ec713cb60000000000000002ec713c980000000000000002ec6d3c7a0000000000000002ec6d3c5e0000000000000002ec693c4000003eb80762a402ec693c22003b1539f5b5c002ec653c041000000000000002ec653bf40000000000000002ec613bd80000000000000002ec613bba0000000000000002ec5d3b9c0000000000000002ec5d3b7e0,
  0x2ed6549f80000000000000002ed6549da0000000000000002ed6149bc0000000000000002ed6149a00000000000000002ed5d49820000000000000002ed5949640000000000000002ed5949460000000000000002ed5549280000000000000002ed55490a0000000000000002ed5148ee0000000000000002ed5148d00000000000000002ed4d48b20000000000000002ed4d48940000000000000002ed4948760000000000000002ed4948580000000000000002ed45483c0000000000000002ed45481e0000000000000002ed4148000000000000000002ed4147e20000000000000002ed3d47c40000000000000002ed3d47a60000fba81da42c02ed39478a0000769003eea402ed39476c1000000000000002ed35475c0000000000000002ed35473e0000000000000002ed3147200000000000000002ed3147020000000000000002ed2d46e60000000000000002ed2d46c80000000000000002ed2946aa0000000000000002ed29468c0000000000000002ed25466e0000000000000002ed2546520000000000000002ed2146340000000000000002ed2146160000000000000002ed1d45f80000000000000004ed1945da0000000000000002ed1945be0000000000000004ed1545a00000000000000002ed1545820000000000000002ed1145640000000000000002ed1145460000000000000002ed0d45280000000000000002ed0d450c0000000000000002ed0944ee0000000000000002ed0944d00000000000000002ed0544b20000000000000002ed0544940000000000000002ed0144780000000000000002ed01445a0000000000000002ecfd443c0000000000000002ecfd441e0000000000000002ecf944000000000000000002ecf943e40000000000000002ecf543c60000000000000002ecf543a80000000000000002ecf1438a0000000000000002eced436c0000000000000002eced43500000000000000002ece943320000000000000002ece943140000000000000002ece542f60000000000000002ece542d80000000000000002ece142bc0,
  0x2ede951520000000000000002ede551340000000000000002ede551160000000000000002ede150f80000000000000002ede150da0000000000000002eddd50be0000000000000002eddd50a00000000000000002edd950820000000000000002edd950640000000000000002edd55046000056d80edc2804edd1502800076e002b68b402edd1500a2000000000000002edd150000000000000000002edcd4fe20000000000000002edcd4fc40000000000000002edc94fa60000000000000002edc94f8a0000000000000002edc54f6c0000000000000002edc54f4e0000000000000002edc14f300000000000000002edc14f120000000000000002edbd4ef40000000000000002edbd4ed60000000000000002edb94eba0000000000000002edb94e9c0000000000000002edb54e7e0000000000000002edb54e600000000000000002edb14e420000000000000002edb14e240000000000000002edad4e060000000000000002edad4dea0000000000000002eda94dcc0000000000000002eda94dae0000000000000002eda54d900000000000000002eda54d720000000000000002eda14d540000000000000004ed9d4d360000000000000002ed9d4d1a0000000000000004ed994cfc0000000000000002ed994cde0000000000000002ed954cc00000000000000002ed954ca20000000000000002ed914c840000000000000002ed914c680000000000000002ed8d4c4a0000000000000002ed8d4c2c0000000000000002ed894c0e0000000000000002ed894bf00000000000000002ed854bd20000000000000002ed854bb60000000000000002ed814b980000000000000002ed814b7a0000000000000002ed7d4b5c0000000000000002ed7d4b3e0000000000000002ed794b200000000000000002ed794b040000000000000002ed754ae60000000000000002ed754ac80000000000000002ed714aaa0000000000000002ed714a8c0000000000000002ed6d4a6e0000000000000002ed6d4a500000000000000002ed694a340000000000000002ed694a160,
  0x2ee6958b40000000000000002ee6558960000000000000002ee65587a0000000000000002ee61585c0000000000000002ee61583e0000000000000002ee5d58200000000000000002ee5d58020000000000000002ee5957e40000000000000002ee5957c60000000000000002ee5557a80001f9a83b92b002ee55578a0003b9281f9a3002ee51576e1000000000000002ee51575e0000000000000002ee4d57400000000000000002ee4d57220000000000000002ee4957040000000000000002ee4956e60000000000000002ee4556c80000000000000002ee4556aa0000000000000002ee41568c0000000000000002ee41566e0000000000000002ee3d56520000000000000002ee3d56340000000000000002ee3956160000000000000002ee3955f80000000000000002ee3555da0000000000000002ee3555bc0000000000000002ee31559e0000000000000002ee3155800000000000000002ee2d55640000000000000002ee2d55460000000000000002ee2955280000000000000002ee29550a0000000000000002ee2554ec0000000000000002ee2554ce0000000000000002ee2154b00000000000000002ee2154920000000000000002ee1d54740000000000000002ee1d54580000000000000002ee19543a0000000000000002ee19541c0000000000000002ee1553fe0000000000000002ee1553e00000000000000002ee1153c20000000000000002ee1153a40000000000000002ee0d53860000000000000002ee0d536a0000000000000002ee09534c0000000000000002ee09532e0000000000000002ee0553100000000000000002ee0552f20000000000000002ee0152d40000000000000002ee0152b60000000000000002edfd52980000000000000002edfd527c0000000000000002edf9525e0000000000000002edf952400000000000000002edf552220000000000000002edf552040000000000000002edf151e60000000000000002edf151c80000000000000002eded51aa0000000000000002eded518e0000000000000002ede951700,
  0x2eee5601c0000000000000004eee15ffe0000000000000002eee15fe00000000000000002eee15fc20000000000000002eedd5fa40000000000000002eedd5f860000000000000002eed95f680000000000000002eed95f4a0000000000000002eed55f2c0000000000000002eed55f100000000000000002eed15ef20000000000000002eed15ed40000000000000002eecd5eb60000000000000002eecd5e980000000000000002eec95e7a0000000000000002eec95e5c0000000000000002eec55e3e0000000000000002eec55e200000000000000002eec15e020000000000000002eec15de40000000000000002eebd5dc60000000000000002eebd5da80000000000000002eeb95d8c0000000000000002eeb95d6e0000fd381dd5ac02eeb55d50001dd588fd363c02eeb55d321000000000000002eeb15d220000000000000002eeb15d040000000000000002eead5ce60000000000000002eead5cc80000000000000002eea95caa0000000000000002eea95c8c0000000000000004eea55c6e0000000000000002eea55c500000000000000002eea55c340000000000000002eea15c160000000000000002eea15bf80000000000000002ee9d5bda0000000000000002ee9d5bbc0000000000000002ee995b9e0000000000000002ee995b800000000000000002ee955b620000000000000002ee955b440000000000000002ee915b260000000000000002ee915b080000000000000002ee8d5aec0000000000000002ee8d5ace0000000000000002ee895ab00000000000000002ee895a920000000000000002ee855a740000000000000002ee855a560000000000000002ee815a380000000000000002ee815a1a0000000000000002ee7d59fc0000000000000002ee7d59de0000000000000002ee7959c00000000000000002ee7959a40000000000000002ee7559860000000000000002ee7559680000000000000002ee71594a0000000000000002ee71592c0000000000000002ee6d590e0000000000000002ee6d58f00000000000000002ee6958d20,
  0x2ef6167940000000000000002ef6167760000000000000002ef5d67580000000000000002ef5d673a0000000000000002ef59671c0000000000000002ef5966fe0000000000000002ef5566e20000000000000002ef5566c40000000000000002ef5166a60000000000000002ef5166880000000000000002ef4d666a0000000000000002ef4d664c0000000000000002ef49662e0000000000000002ef4966100000000000000002ef4565f20000000000000002ef4565d40000000000000002ef4165b60000000000000002ef4165980000000000000002ef3d657a0000000000000002ef3d655c0000000000000002ef39653e0000000000000002ef3965200000000000000002ef3565020000000000000002ef3564e40000000000000002ef3164c60000000000000002ef3164a80000000000000004ef2d648c0000000000000002ef2d646e0000000000000002ef2d64500000000000000002ef2964320000000000000002ef2964140000000000000002ef2563f60000000000000002ef2563d80000000000000002ef2163ba0000000000000002ef21639c0000000000000002ef1d637e0000000000000002ef1d63600000000000000002ef1963420000000000000002ef1963240000000000000002ef1563060000000000000002ef1562e80000000000000002ef1162ca0000000000000002ef1162ac0000000000000002ef0d628e0000000000000002ef0d62720000000000000002ef0962540000000000000002ef0962360000000000000002ef0562180000000000000002ef0561fa0000000000000002ef0161dc0000000000000002ef0161be0000000000000002eefd61a00000000000000002eefd61820000000000000002eef961640000000000000002eef961460000000000000002eef561280000000000000002eef5610a0000000000000002eef160ec0000000000000002eef160ce0000000000000002eeed60b20000000000000002eeed60940000000000000002eee960760000000000000002eee960580000000000000004eee5603a0,
  0x2efd96f120000000000000002efd96ef40000000000000002efd96ed60000000000000002efd56eb80000000000000002efd56e9a0000000000000002efd16e7c0000000000000002efd16e5e0000000000000002efcd6e400000000000000002efcd6e220000000000000002efc96e040000000000000002efc96de60000000000000002efc56dc80000000000000002efc56daa0000000000000002efc16d8c0000000000000002efc16d6e0000000000000002efbd6d500000000000000002efbd6d320000000000000002efb96d140000000000000002efb96cf60000000000000004efb56cd80000000000000002efb56cba0000000000000002efb56c9c0000000000000002efb16c7e0000000000000002efb16c600000000000000002efad6c420000000000000002efad6c240000000000000002efa96c060000000000000002efa96be80000000000000002efa56bca0000000000000002efa56bac0000000000000002efa16b8e0000000000000002efa16b700000000000000002ef9d6b520000000000000002ef9d6b340000000000000002ef996b160000000000000002ef996af80000000000000002ef956ada0000000000000002ef956abc0000000000000002ef916a9e0000000000000002ef916a800000000000000004ef8d6a620000000000000002ef8d6a460000000000000002ef8d6a280000000000000002ef896a0a0000000000000002ef8969ec0000000000000002ef8569ce0000000000000002ef8569b00000000000000002ef8169920000000000000002ef8169740000000000000002ef7d69560000000000000002ef7d69380000000000000002ef79691a0000000000000002ef7968fc0000000000000002ef7568de0000000000000002ef7568c00000000000000002ef7168a20000000000000002ef7168840000000000000002ef6d68660000000000000002ef6d68480000000000000002ef69682a0000000000000002ef69680c0000000000000002ef6567ee0000000000000002ef6567d00000000000000004ef6167b20,
  0x2f05176920000000000000002f05176740000000000000002f04d76560000000000000002f04d76380000000000000004f049761a0000000000000002f04975fc0000000000000002f04975de0000000000000002f04575c00000000000000002f04575a20000000000000002f04175840000000000000002f04175660000000000000002f03d75480000000000000002f03d752a0000000000000002f039750c0000000000000002f03974ee0000000000000002f03574d00000000000000002f03574b20000000000000002f03174940000000000000002f03174760000000000000002f03174580000000000000002f02d743a0000000000000002f02d741c0000000000000002f02973fe0000000000000002f02973e00000000000000002f02573c20000000000000002f02573a40000000000000002f02173860000000000000002f02173680000000000000002f01d734a0000000000000002f01d732c0000000000000002f019730e0000000000000002f01972f00000000000000004f01572d20000000000000002f01572b40000000000000002f01572960000000000000002f01172780000000000000002f011725a0000000000000002f00d723c0000000000000002f00d721e0000000000000002f00972000000000000000002f00971e20000000000000002f00571c40000000000000002f00571a60000000000000002f00171880000000000000002f001716a0000000000000002effd714c0000000000000002effd712e0000000000000002eff971100000000000000002eff970f20000000000000002eff970d40000000000000002eff570b60000000000000002eff570980000000000000002eff1707a0000000000000002eff1705c0000000000000002efed703e0000000000000002efed70200000000000000002efe970020000000000000002efe96fe40000000000000002efe56fc60000000000000002efe56fa80000000000000002efe16f8a0000000000000002efe16f6c0000000000000002efdd6f4e0000000000000002efdd6f300,
  0x4f0c57e080000000000000002f0c57dea0000000000000002f0c57dcc0000000000000002f0c17dae0000000000000002f0c17d900000000000000002f0bd7d720000000000000002f0bd7d540000000000000002f0b97d340000000000000002f0b97d160000000000000002f0b57cf80000000000000002f0b57cda0000000000000002f0b17cbc0000000000000002f0b17c9e0000000000000002f0b17c800000000000000002f0ad7c620000000000000002f0ad7c440000000000000002f0a97c260000000000000002f0a97c080000000000000002f0a57bea0000000000000002f0a57bcc0000000000000002f0a17bae0000000000000002f0a17b900000000000000002f09d7b720000000000000002f09d7b5400007f900f08a802f09d7b360001e1180ff12c02f0997b181000000000000002f0997b080000000000000002f0957aea0000000000000002f0957acc0000000000000002f0917aae0000000000000002f0917a900000000000000002f0917a720000000000000002f08d7a540000000000000002f08d7a360000000000000002f0897a180000000000000002f08979fa0000000000000002f08579dc0000000000000002f08579be0000000000000002f081799e0000000000000002f08179800000000000000002f07d79620000000000000002f07d79440000000000000004f07979260000000000000002f07979080000000000000002f07978ea0000000000000002f07578cc0000000000000002f07578ae0000000000000002f07178900000000000000002f07178720000000000000002f06d78540000000000000002f06d78360000000000000002f06978180000000000000002f06977fa0000000000000002f06577dc0000000000000002f06577be0000000000000004f06177a00000000000000002f06177820000000000000002f06177640000000000000002f05d77460000000000000002f05d77280000000000000002f059770a0000000000000002f05976ec0000000000000002f05576ce0000000000000002f05576b00,
  0x2f139858e0000000000000002f13985700000000000000002f13585520000000000000002f13585340000000000000002f13585160000000000000002f13184f80000000000000002f13184da0000000000000002f12d84bc0000000000000002f12d849e0000000000000002f12984800000000000000002f12984620000000000000002f12584440000000000000002f12584260000000000000004f12184080000000000000002f12183e80000000000000002f12183ca0000000000000002f11d83ac0000000000000002f11d838e0000000000000002f11983700000000000000002f11983520000000000000002f11583340000000000000002f11583160000000000000002f11182f80000000000000002f11182da0000000000000002f11182bc0000000000000002f10d829e0000000000000002f10d82800000000000000002f10982620000000000000002f10982440000000000000002f10582260000000000000002f10582060000000000000002f10181e80000000000000002f10181ca0000000000000004f0fd81ac0000000000000002f0fd818e0000000000000002f0fd81700000000000000002f0f981520000000000000002f0f981340000000000000002f0f581160000000000000002f0f580f80000000000000002f0f180da0000000000000002f0f180bc0000000000000002f0ed809e0000000000000002f0ed80800000000000000002f0ed80620000000000000002f0e980440000000000000002f0e980260000000000000002f0e580080000000000000002f0e57fea0000000000000002f0e17fca0000000000000002f0e17fac0000000000000002f0dd7f8e0000000000000002f0dd7f700000000000000002f0d97f520000000000000002f0d97f340000000000000002f0d97f160000000000000002f0d57ef80000000000000002f0d57eda0000000000000002f0d17ebc0000000000000002f0d17e9e0000000000000002f0cd7e800000000000000002f0cd7e620000000000000002f0c97e440000000000000002f0c97e260,
  0x2f1a98cfe0000000000000002f1a98ce00000000000000002f1a58cc20000000000000002f1a58ca40000000000000002f1a18c840000000000000002f1a18c660000000000000002f1a18c480000000000000002f19d8c2a0000000000000002f19d8c0c0000000000000002f1998bee0000000000000002f1998bd00000000000000002f1958bb20000000000000002f1958b940000000000000002f1958b760000000000000002f1918b560000000000000002f1918b380000000000000002f18d8b1a0000000000000002f18d8afc0000000000000002f1898ade0000000000000002f1898ac00000000000000002f1858aa20000000000000002f1858a840000000000000002f1858a660000000000000002f1818a480000000000000002f1818a2a0000000000000002f17d8a0a0000000000000002f17d89ec0000000000000002f17989ce0000000000000002f17989b00000000000000002f1758992000020001e2bac02f175897400003c5800402002f17589571000000000000002f17589540000000000000002f17189360000000000000002f17189180000000000000002f16d88fa0000000000000002f16d88dc0000000000000002f16988be0000000000000002f169889e0000000000000002f16588800000000000000002f16588620000000000000002f16588440000000000000002f16188260000000000000002f16188080000000000000002f15d87ea0000000000000002f15d87cc0000000000000002f15987ae0000000000000002f15987900000000000000002f15587720000000000000002f15587540000000000000002f15587360000000000000002f15187160000000000000002f15186f80000000000000002f14d86da0000000000000002f14d86bc0000000000000002f149869e0000000000000002f14986800000000000000002f14586620000000000000002f14586440000000000000002f14586260000000000000002f14186080000000000000002f14185ea0000000000000002f13d85cc0000000000000002f13d85ae0,
  0x2f219947e0000000000000002f21594600000000000000002f21594420000000000000002f21594240000000000000002f21194040000000000000002f21193e60000000000000002f20d93c80000000000000002f20d93aa0000000000000002f209938c0000000000000002f209936e0000000000000002f20993500000000000000002f20593320000000000000002f20593120000000000000002f20192f40000000000000002f20192d60000000000000002f1fd92b80000000000000002f1fd929a0000000000000002f1fd927c0000000000000002f1f9925e0000000000000002f1f992400000000000000002f1f592220000000000000002f1f592020000000000000002f1f191e40000000000000002f1f191c60000000000000004f1ed91a80000000000000002f1ed918a0000000000000002f1ed916c0000000000000002f1e9914e0000000000000002f1e991300000000000000002f1e591100000000000000002f1e590f20000000000000002f1e190d40000000000000002f1e190b60000000000000002f1e190980000000000000002f1dd907a0000000000000002f1dd905c0000000000000002f1d9903e0000000000000002f1d990200000000000000002f1d590000000000000000002f1d58fe20000000000000002f1d58fc40000000000000002f1d18fa60000000000000002f1d18f880000000000000002f1cd8f6a0000000000000002f1cd8f4c0000000000000002f1c98f2e0000000000000002f1c98f100000000000000002f1c58ef00000000000000002f1c58ed20000000000000002f1c58eb40000000000000002f1c18e960000000000000002f1c18e780000000000000002f1bd8e5a0000000000000002f1bd8e3c0000000000000002f1b98e1e0000000000000002f1b98e00000200603c67b002f1b98de200078cf8400bb402f1b58dc21000000000000002f1b58db20000000000000002f1b18d940000000000000002f1b18d760000000000000002f1b18d580000000000000002f1ad8d3a0000000000000002f1ad8d1c0,
  0x2f2859c100000000000000002f2859bf20000000000000002f2819bd40000000000000002f2819bb60000000000000002f2819b960000000000000002f27d9b780000000000000002f27d9b5a0000000000000002f2799b3c0000000000000002f2799b1e0000000000000002f2759b000000000000000002f2759ae00000000000000002f2759ac20000000000000002f2719aa40000000000000002f2719a860000000000000002f26d9a680000000000000002f26d9a4a0000000000000004f2699a2c0000000000000002f2699a0c0000000000000002f26999ee0000000000000002f26599d00000000000000002f26599b20000000000000002f26199940000000000000002f26199760000000000000004f25d99580000000000000002f25d99380000000000000002f25d991a0000000000000002f25998fc0000000000000002f25998de0000000000000002f25598c00000000000000002f25598a20000000000000004f25198840000000000000002f25198640000000000000002f25198460000000000000002f24d98280000000000000002f24d980a0000000000000002f24997ec0000000000000002f24997ce0000000000000004f24597b00000000000000002f24597900000000000000002f24597720000000000000002f24197540000000000000002f24197360000000000000002f23d97180000000000000002f23d96fa0000000000000004f23996dc0000000000000002f23996bc0000000000000002f239969e0000000000000002f23596800000000000000002f23596620000000000000002f23196440000000000000002f23196260000000000000004f22d96080000000000000002f22d95ea0000000000000002f22d95ca0000000000000002f22995ac0000000000000002f229958e0000000000000002f22595700000000000000002f22595520000000000000002f22195340000000000000002f22195160000000000000002f22194f60000000000000002f21d94d80000000000000002f21d94ba0000000000000002f219949c0,
  0x2f2f1a3980000000000000002f2f1a3780000000000000002f2eda35a0000000000000002f2eda33c0000000000000002f2e9a31e0000000000000002f2e9a3000000000000000002f2e9a2e20000000000000002f2e5a2c20000000000000002f2e5a2a40000000000000002f2e1a2860000000000000002f2e1a2680000000000000002f2dda24a0000000000000002f2dda22a0000000000000002f2dda20c0000000000000002f2d9a1ee0000000000000002f2d9a1d00000000000000002f2d5a1b20000000000000002f2d5a1940000000000000002f2d1a1740000000000000002f2d1a1560000000000000002f2d1a1380000000000000002f2cda11a0000000000000002f2cda0fc0000000000000002f2c9a0de0000000000000002f2c9a0be0000000000000002f2c9a0a00000000000000002f2c5a0820000000000000002f2c5a0640000202803caa002f2c1a0460001e5601013ac02f2c1a0281000000000000002f2c1a0180000000000000002f2bd9ff80000000000000002f2bd9fda0000000000000002f2b99fbc0000000000000002f2b99f9e0000000000000002f2b99f800000000000000002f2b59f620000000000000002f2b59f420000000000000002f2b19f240000000000000002f2b19f060000000000000002f2ad9ee80000000000000002f2ad9eca0000000000000002f2ad9eac0000000000000002f2a99e8c0000000000000002f2a99e6e0000000000000002f2a59e500000000000000002f2a59e320000000000000004f2a19e140000000000000002f2a19df60000000000000002f2a19dd60000000000000002f29d9db80000000000000002f29d9d9a0000000000000002f2999d7c0000000000000002f2999d5e0000000000000002f2999d400000000000000002f2959d200000000000000002f2959d020000000000000002f2919ce40000000000000002f2919cc60000000000000002f28d9ca80000000000000002f28d9c8a0000000000000002f28d9c6a0000000000000002f2899c4c0000000000000002f2899c2e0,
  0x2f35dab300000000000000002f359ab120000000000000002f359aaf20000000000000002f355aad40000000000000002f355aab60000000000000002f351aa980000000000000002f351aa7a0000000000000002f351aa5a0000000000000002f34daa3c0000000000000002f34daa1e0000000000000002f349aa000000000000000002f349a9e20000000000000002f349a9c20000000000000002f345a9a40000000000000002f345a9860000000000000002f341a9680000000000000002f341a94a0000000000000002f341a92a0000000000000002f33da90c0000000000000002f33da8ee0000000000000002f339a8d00000000000000002f339a8b20000000000000002f335a8920000000000000002f335a8740000000000000002f335a8560000000000000002f331a8380000000000000002f331a81a0000000000000002f32da7fc0000000000000002f32da7dc0000000000000002f32da7be0000000000000002f329a7a00000000000000002f329a7820000000000000002f325a7640000000000000002f325a7440000000000000004f321a7260000000000000002f321a7080000000000000002f321a6ea0000000000000002f31da6cc0000000000000002f31da6ac0000000000000002f319a68e0000000000000002f319a6700000000000000002f319a6520000000000000002f315a6340000000000000002f315a6140000000000000002f311a5f60000000000000002f311a5d80000000000000002f311a5ba0000000000000002f30da59c0000000000000002f30da57e0000000000000002f309a55e0000000000000002f309a5400000000000000002f305a5220000000000000002f305a5040000000000000002f305a4e60000000000000002f301a4c60000000000000002f301a4a80000000000000002f2fda48a0000000000000002f2fda46c0000000000000002f2fda44e0000000000000002f2f9a42e0000000000000002f2f9a4100000000000000002f2f5a3f20000000000000002f2f5a3d40000000000000002f2f1a3b60,
  0x3cf00204a002f3c1b2a81000000000000002f3c1b2980000000000000004f3bdb2780000000000000002f3bdb25a0000000000000002f3bdb23c0000000000000002f3b9b21e0000000000000002f3b9b2000000000000000002f3b5b1e0000087f01e74ac02f3b5b1c200079d2821fbb402f3b5b1a43000000000000002f3b5b19c0000000000000002f3b1b17c0000000000000002f3b1b15e0000000000000002f3adb1400000000000000002f3adb1220000000000000002f3adb1020000000000000002f3a9b0e40000000000000002f3a9b0c60000000000000002f3a5b0a80000000000000002f3a5b08a0000000000000004f3a1b06a0000000000000002f3a1b04c0000000000000002f3a1b02e0000000000000002f39db0100000000000000002f39daff00000000000000002f399afd20000000000000002f399afb40000000000000002f399af960000000000000002f395af780000000000000002f395af580000000000000002f391af3a0000000000000002f391af1c0000000000000002f391aefe0000000000000002f38daede0000000000000002f38daec00000000000000002f389aea20000000000000002f389ae840000000000000002f389ae660000000000000002f385ae460000000000000002f385ae280000000000000002f381ae0a0000000000000002f381adec0000000000000002f381adcc0000000000000002f37dadae0000000000000002f37dad900000000000000002f379ad720000000000000002f379ad540000000000000004f375ad340000000000000002f375ad160000000000000002f375acf80000000000000002f371acda0000000000000002f371acbc0000000000000002f36dac9c0000000000000002f36dac7e0000000000000002f36dac600000000000000002f369ac420000000000000002f369ac240000000000000002f365ac040000000000000002f365abe60000000000000002f365abc80000000000000002f361abaa0000000000000002f361ab8a0000000000000002f35dab6c0000000000000002f35dab4e0,
  0x2f425ba260000000000000002f425ba060000000000000002f425b9e80000000000000002f421b9ca0000000000000002f421b9ac0000000000000002f41db98c0000000000000002f41db96e000040b007a0a402f41db95000007a08040aa402f419b9321000000000000002f419b9200000000000000002f419b9020000000000000002f415b8e40000000000000002f415b8c60000000000000002f411b8a60000000000000002f411b8880000000000000002f411b86a0000000000000002f40db84c0000000000000002f40db82c0000000000000002f409b80e0000000000000002f409b7f00000000000000002f409b7d20000000000000002f405b7b20000000000000002f405b7940000000000000002f401b7760000000000000002f401b7580000000000000002f401b7380000000000000002f3fdb71a0000000000000002f3fdb6fc0000000000000002f3f9b6de0000000000000002f3f9b6be0000000000000002f3f9b6a00000000000000002f3f5b6820000000000000002f3f5b6640000000000000002f3f1b6440000000000000002f3f1b6260000000000000002f3f1b6080000000000000002f3edb5ea0000000000000002f3edb5ca0000000000000002f3e9b5ac0000000000000002f3e9b58e0000000000000002f3e9b5700000000000000002f3e5b5520000000000000002f3e5b5320000000000000002f3e1b5140000000000000002f3e1b4f60000000000000002f3e1b4d80000000000000002f3ddb4b80000000000000002f3ddb49a00002c70079ea402f3d9b47c0001e7a80b1bac02f3d9b45e2000000000000002f3d9b4520000000000000002f3d5b4340000000000000002f3d5b4160000000000000002f3d5b3f60000000000000002f3d1b3d80000000000000002f3d1b3ba0000000000000002f3cdb39c0000000000000002f3cdb37c0000000000000002f3cdb35e0000000000000002f3c9b3400000000000000002f3c9b3220000000000000002f3c5b3020000000000000002f3c5b2e4000081280f3ba802f3c5b2c60,
  0x2f48dc1c80000000000000002f489c1a80000000000000002f489c18a0000000000000004f485c16c0000000000000002f485c14e0000000000000002f485c12e0000000000000002f481c1100000000000000002f481c0f20000000000000004f47dc0d20000000000000002f47dc0b40000000000000002f47dc0960000000000000002f479c0780000000000000002f479c0580000000000000002f479c03a0000000000000002f475c01c0000000000000002f475bffe0000000000000002f471bfde0000000000000002f471bfc00000000000000002f471bfa20000000000000002f46dbf820000000000000002f46dbf640000000000000002f469bf460000000000000002f469bf280000000000000002f469bf080000000000000002f465beea0000000000000002f465becc0000000000000002f461beae0000000000000002f461be8e0000000000000002f461be700000000000000002f45dbe520000000000000002f45dbe320000000000000002f459be140000000000000002f459bdf60000000000000002f459bdd80000000000000002f455bdb80000000000000002f455bd9a0000000000000004f451bd7c0000000000000002f451bd5e0000000000000002f451bd3e0000000000000002f44dbd200000000000000002f44dbd020000000000000002f44dbce40000000000000002f449bcc40000000000000002f449bca60000000000000002f445bc880000000000000002f445bc680000000000000002f445bc4a0000000000000002f441bc2c0000000000000002f441bc0e0000000000000002f43dbbee0000000000000002f43dbbd00000000000000002f43dbbb20000000000000002f439bb940000000000000002f439bb740000000000000002f435bb560000000000000002f435bb380000000000000002f435bb1a0000000000000002f431bafa0000000000000002f431badc0000000000000002f42dbabe0000000000000002f42dbaa00000000000000002f42dba800000000000000002f429ba620000000000000002f429ba440,
  0x2f4edc9560000000000000002f4edc9360000000000000004f4e9c9180000000000000002f4e9c8fa0000000000000002f4e9c8da0000000000000002f4e5c8bc0000000000000002f4e5c89e0000000000000002f4e5c8800000000000000002f4e1c8600000000000000002f4e1c8420000000000000002f4ddc8240000000000000002f4ddc8040000000000000002f4ddc7e60000000000000002f4d9c7c80000000000000002f4d9c7a80000000000000002f4d5c78a0000000000000002f4d5c76c0000000000000002f4d5c74c0000000000000002f4d1c72e0000000000000002f4d1c7100000000000000002f4d1c6f20000000000000002f4cdc6d20000000000000002f4cdc6b40000000000000002f4c9c6960000000000000002f4c9c6760000000000000002f4c9c6580000000000000002f4c5c63a0000000000000002f4c5c61c0000000000000002f4c1c5fc0000000000000002f4c1c5de0000000000000002f4c1c5c00000000000000002f4bdc5a00000000000000002f4bdc5820000000000000002f4b9c5640000000000000002f4b9c5440000000000000002f4b9c5260000000000000002f4b5c5080000dd683d29b002f4b5c4ea0000f4a80375a802f4b5c4ca4000000000000002f4b1c4c40000000000000002f4b1c4a60000000000000002f4b1c4860000000000000002f4adc4680000000000000002f4adc44a0000000000000002f4a9c42a0000000000000002f4a9c40c0000000000000002f4a9c3ee0000000000000002f4a5c3d00000000000000002f4a5c3b00000000000000002f4a5c3920000000000000002f4a1c3740000000000000002f4a1c3540000000000000002f49dc3360000000000000002f49dc3180000000000000002f49dc2fa0000000000000002f499c2da0000000000000002f499c2bc0000000000000002f495c29e0000000000000002f495c27e0000000000000002f495c2600000000000000002f491c2420000000000000002f491c2240000000000000002f48dc2040000000000000002f48dc1e60,
  0x2f551d0f00000000000000002f54dd0d00000000000000002f54dd0b20000000000000004f549d0940000000000000002f549d0740000000000000002f549d0560000000000000002f545d0380000000000000002f545d01a0000000000000002f545cffa0000000000000002f541cfdc0000000000000002f541cfbe0000000000000002f53dcf9e0000000000000002f53dcf800000000000000002f53dcf620000000000000002f539cf420000000000000002f539cf240000000000000002f539cf060000000000000002f535cee60000000000000002f535cec80000000000000002f531ceaa0000000000000002f531ce8a0000000000000002f531ce6c0000000000000002f52dce4e0000000000000002f52dce2e0000000000000002f529ce100000000000000002f529cdf20000000000000002f529cdd20000000000000002f525cdb40000000000000002f525cd960000000000000002f525cd760000000000000002f521cd580000000000000002f521cd3a0000000000000002f51dcd1a0000000000000002f51dccfc0000000000000002f51dccde0000000000000002f519ccbe0000000000000002f519cca00000000000000004f515cc820000000000000002f515cc64000103a81ea1ac02f515cc4400007a88040ea402f511cc261000000000000002f511cc160000000000000002f511cbf60000000000000002f50dcbd80000000000000002f50dcbba0000000000000002f50dcb9c0000000000000002f509cb7c0000000000000002f509cb5e0000000000000002f505cb400000000000000002f505cb200000000000000002f505cb020000000000000002f501cae40000000000000002f501cac40000000000000004f4fdcaa60000000000000002f4fdca880000000000000002f4fdca680000000000000002f4f9ca4a0000000000000002f4f9ca2c0000000000000002f4f9ca0c0000000000000002f4f5c9ee0000000000000002f4f5c9d00000000000000002f4f1c9b20000000000000002f4f1c9920000000000000002f4f1c9740,
  0x2f5b1d89c0000000000000002f5add87c0000000000000002f5add85e0000000000000002f5add8400000000000000002f5a9d8200000000000000002f5a9d8020000000000000002f5a9d7e40000000000000002f5a5d7c40000000000000002f5a5d7a60000000000000002f5a1d7860000000000000002f5a1d7680000000000000002f5a1d74a0000000000000002f59dd72a0000000000000002f59dd70c0000000000000002f59dd6ee0000000000000002f599d6ce0000000000000002f599d6b00000000000000002f595d6920000000000000002f595d6720000000000000002f595d6540000000000000002f591d6360000000000000002f591d6160000000000000002f591d5f80000000000000002f58dd5da0000000000000002f58dd5ba0000000000000002f589d59c0000000000000002f589d57e0000000000000002f589d55e0000000000000002f585d5400000000000000002f585d5220000000000000004f581d5020000000000000002f581d4e40000000000000002f581d4c60000000000000002f57dd4a60000000000000002f57dd4880000000000000002f57dd46a0000000000000002f579d44a0000000000000002f579d42c0000000000000004f575d40e0000000000000002f575d3ee0000000000000002f575d3d00000000000000002f571d3b00000000000000002f571d3920000000000000002f571d3740000000000000002f56dd3540000000000000002f56dd3360000000000000002f569d3180000000000000002f569d2f80000000000000002f569d2da0000000000000002f565d2bc0000000000000002f565d29c0000000000000002f565d27e0000000000000002f561d2600000000000000002f561d2400000000000000002f55dd2220000000000000002f55dd2040000000000000002f55dd1e40000000000000002f559d1c60000000000000002f559d1a80000000000000002f559d1880000000000000002f555d16a0000000000000002f555d14c0000000000000002f551d12c0000000000000002f551d10e0,
  0x2f60de03c0000000000000002f60de01c0000000000000002f60ddffe0000000000000002f609dfe00000000000000002f609dfc00000000000000002f609dfa20000000000000002f605df820000000000000002f605df640000000000000004f601df460000000000000002f601df260000000000000002f601df080000000000000002f5fddeea0000000000000002f5fddeca0000000000000002f5fddeac0000000000000002f5f9de8c0000000000000002f5f9de6e0000000000000002f5f9de500000000000000002f5f5de300000000000000002f5f5de120000000000000002f5f1ddf40000000000000002f5f1ddd40000000000000002f5f1ddb60000000000000002f5eddd980000000000000002f5eddd780000000000000002f5eddd5a0000000000000002f5e9dd3a0000000000000002f5e9dd1c0000000000000002f5e5dcfe0000000000000002f5e5dcde0000000000000002f5e5dcc00000000000000002f5e1dca20000000000000002f5e1dc820000000000000002f5e1dc640000000000000002f5dddc460000000000000002f5dddc260000000000000002f5d9dc080000000000000002f5d9dbe80000000000000002f5d9dbca0000000000000002f5d5dbac0000000000000002f5d5db8c0000000000000002f5d5db6e0000000000000002f5d1db500000000000000002f5d1db300000000000000002f5cddb120000000000000002f5cddaf40000000000000002f5cddad40000000000000002f5c9dab6000082280f5ba802f5c9da960003d6e02089b002f5c9da781000000000000002f5c5da680000000000000002f5c5da4a0000000000000002f5c5da2a0000000000000002f5c1da0c0000000000000002f5c1d9ee0000000000000002f5c1d9ce0000000000000002f5bdd9b00000000000000002f5bdd9900000000000000002f5b9d9720000000000000002f5b9d9540000000000000002f5b9d9340000000000000002f5b5d9160000000000000002f5b5d8f80000000000000002f5b5d8d80000000000000002f5b1d8ba0,
  0x2f66de7de0000000000000002f669e7c00000000000000002f669e7a00000000000000002f669e7820000000000000002f665e7620000000000000002f665e7440000000000000002f665e7260000000000000002f661e7060000000000000002f661e6e80000000000000002f65de6c80000000000000002f65de6aa0000000000000002f65de68c0000000000000002f659e66c0000000000000002f659e64e0000000000000002f659e62e0000000000000002f655e6100000000000000002f655e5f20000000000000002f655e5d20000000000000002f651e5b40000000000000002f651e5960000000000000002f64de5760000000000000002f64de5580000000000000002f64de5380000000000000002f649e51a0000000000000002f649e4fc0000000000000002f649e4dc0000000000000002f645e4be0000000000000002f645e49e0000000000000002f645e4800000000000000002f641e4620000000000000002f641e4420000000000000002f63de4240000000000000002f63de4060000000000000002f63de3e60000000000000002f639e3c80000000000000002f639e3a80000000000000002f639e38a0000000000000002f635e36c0000000000000002f635e34c0000000000000002f631e32e0000000000000002f631e30e0000000000000002f631e2f00000000000000002f62de2d20000000000000002f62de2b20000000000000002f62de2940000000000000002f629e2760000000000000002f629e2560000000000000002f629e2380000000000000002f625e21800104a19ec14bc02f625e1fa00007b080412a402f621e1dc1000000000000002f621e1cc0000000000000002f621e1ac0000000000000004f61de18e0000000000000002f61de16e0000000000000002f61de1500000000000000002f619e1320000000000000002f619e1120000000000000002f619e0f40000000000000002f615e0d60000000000000002f615e0b60000000000000002f615e0980000000000000002f611e0780000000000000002f611e05a0,
  0x2f6c9ef920000000000000002f6c9ef740000000000000002f6c5ef540000000000000002f6c5ef360000000000000002f6c1ef160000000000000002f6c1eef80000000000000002f6c1eeda0000000000000002f6bdeeba0000000000000002f6bdee9c0000000000000002f6bdee7c0000000000000002f6b9ee5e0000000000000002f6b9ee3e0000000000000002f6b9ee200000000000000002f6b5ee020000000000000002f6b5ede20000000000000004f6b1edc40000000000000002f6b1eda40000000000000002f6b1ed860000000000000002f6aded680000000000000002f6aded480000000000000002f6aded2a0000000000000002f6a9ed0a0000000000000002f6a9ecec0000000000000002f6a9eccc0000000000000002f6a5ecae0000000000000002f6a5ec900000000000000002f6a5ec700000000000000002f6a1ec520000000000000002f6a1ec320000000000000002f69dec140000000000000002f69debf60000000000000002f69debd60000000000000002f699ebb80000000000000002f699eb980000000000000002f699eb7a0000000000000002f695eb5c0000000000000002f695eb3c0000000000000002f695eb1e0000000000000002f691eafe0000000000000002f691eae00000000000000002f68deac20000000000000002f68deaa20000000000000002f68dea840000000000000002f689ea640000000000000002f689ea460000000000000002f689ea280000000000000002f685ea080000000000000002f685e9ea0000000000000002f685e9ca0000000000000002f681e9ac0000000000000002f681e98e0000000000000002f67de96e0000000000000002f67de9500000000000000002f67de9300000000000000002f679e9120000000000000002f679e8f40000000000000002f679e8d40000000000000002f675e8b60000000000000002f675e8960000000000000002f675e8780000000000000002f671e85a0000000000000002f671e83a0000000000000002f66de81c0000000000000002f66de7fc0,
  0x2f725f74a0000000000000002f721f72a0000000000000002f721f70c0000000000000002f721f6ec0000000000000002f71df6ce0000000000000002f71df6ae0000000000000002f71df6900000000000000002f719f6720000000000000002f719f6520000000000000002f719f6340000000000000002f715f6140000000000000002f715f5f60000000000000002f711f5d60000000000000002f711f5b80000000000000002f711f5980000000000000002f70df57a0000000000000002f70df55c0000000000000002f70df53c0000000000000002f709f51e0000000000000002f709f4fe0000000000000002f709f4e00000000000000002f705f4c00000000000000002f705f4a20000000000000002f705f4840000000000000002f701f4640000000000000002f701f4460000000000000002f6fdf4260000000000000002f6fdf4080000000000000002f6fdf3e80000000000000002f6f9f3ca0000000000000002f6f9f3ac0000000000000002f6f9f38c0000000000000002f6f5f36e0000000000000002f6f5f34e0000000000000002f6f5f3300000000000000002f6f1f3100000000000000002f6f1f2f20000000000000002f6f1f2d40000000000000002f6edf2b40000000000000002f6edf2960000000000000002f6e9f2760000000000000002f6e9f2580000000000000002f6e9f2380000000000000002f6e5f21a0000000000000002f6e5f1fc0000000000000002f6e5f1dc0000000000000002f6e1f1be0000000000000002f6e1f19e0000000000000002f6e1f1800000000000000002f6ddf1600000000000000002f6ddf1420000000000000002f6ddf1240000000000000002f6d9f1040000000000000002f6d9f0e60000000000000002f6d5f0c60000000000000002f6d5f0a80000000000000002f6d5f0880000000000000002f6d1f06a0000000000000002f6d1f04c0000000000000002f6d1f02c0000000000000002f6cdf00e0000000000000002f6cdefee0000000000000002f6cdefd00000000000000002f6c9efb00,
  0x2f77dff040000000000000002f77dfee40000000000000002f77dfec60000000000000002f779fea60000000000000002f779fe880000000000000002f775fe680000000000000002f775fe4a0000000000000002f775fe2a0000000000000002f771fe0c0000000000000002f771fdec0000000000000002f771fdce0000000000000002f76dfdb00000000000000002f76dfd900000000000000002f76dfd720000000000000002f769fd520000000000000002f769fd340000000000000002f769fd140000000000000002f765fcf60000000000000002f765fcd60000000000000002f765fcb80000000000000002f761fc980000000000000002f761fc7a0000000000000004f75dfc5a0000000000000002f75dfc3c0000000000000002f75dfc1e0000000000000002f759fbfe0000000000000002f759fbe00000000000000002f759fbc00000000000000002f755fba20000000000000002f755fb820000000000000002f755fb640000000000000002f751fb440000000000000002f751fb260000000000000002f751fb060000000000000002f74dfae80000000000000002f74dfaca0000000000000002f74dfaaa0000000000000002f749fa8c0000000000000002f749fa6c0000000000000002f749fa4e0000000000000002f745fa2e0000000000000002f745fa100000000000000002f741f9f00000000000000002f741f9d20000000000000002f741f9b40000000000000002f73df9940000000000000002f73df9760000000000000002f73df9560000000000000002f739f9380000000000000002f739f9180000000000000002f739f8fa0000000000000002f735f8da0000000000000002f735f8bc0000000000000002f735f89e0000000000000002f731f87e0000000000000002f731f8600000000000000002f731f8400000000000000002f72df8220000000000000002f72df8020000000000000004f729f7e40000000000000002f729f7c40000000000000002f729f7a60000000000000002f725f7880000000000000002f725f7680,
  0x2f7d606b20000000000000002f7d606920000000000000002f7d606740000000000000002f7d206540000000000000002f7d206360000000000000002f7d206160000000000000002f7ce05f80000000000000002f7ce05d80000000000000004f7ca05ba0000000000000002f7ca059a0000000000000002f7ca057c0000000000000002f7c6055c0000000000000002f7c6053e0000000000000002f7c6051e0000000000000002f7c205000000000000000002f7c204e20000000000000002f7c204c20000000000000002f7be04a40000000000000002f7be04840000000000000002f7be04660000000000000002f7ba04460000000000000002f7ba04280000000000000002f7ba04080000000000000002f7b603ea0000000000000002f7b603ca0000000000000002f7b603ac0000000000000002f7b2038c00020c783de8b002f7b2036e0001ef481063ac02f7b2034e1000000000000002f7ae033e0000000000000002f7ae03200000000000000002f7ae03000000000000000002f7aa02e20000000000000002f7aa02c20000000000000002f7aa02a40000000000000002f7a602840000000000000002f7a602660000000000000002f7a602460000000000000002f7a202280000000000000002f7a202080000000000000002f7a201ea0000000000000002f79e01ca0000000000000002f79e01ac0000000000000002f79e018c0000000000000002f79a016e0000000000000002f79a014e0000000000000004f79601300000000000000002f79601120000000000000002f79600f20000000000000002f79200d40000000000000002f79200b40000000000000002f79200960000000000000002f78e00760000000000000002f78e00580000000000000002f78e00380000000000000002f78a001a0000000000000002f789fffa0000000000000002f789ffdc0000000000000002f785ffbc0000000000000002f785ff9e0000000000000002f785ff7e0000000000000002f781ff600000000000000002f781ff420000000000000002f781ff220,
  0x2f82e0e720000000000000002f82e0e520000000000000004f82a0e340000000000000002f82a0e140000000000000002f82a0df60000000000000002f8260dd60000000000000002f8260db80000000000000002f8260d980000000000000002f8220d7a0000000000000002f8220d5a0000000000000002f8220d3c0000000000000002f81e0d1c0000000000000002f81e0cfe0000000000000002f81e0cde0000000000000002f81a0cc00000000000000002f81a0ca00000000000000002f81a0c820000000000000002f8160c620000000000000002f8160c440000000000000002f8160c240000000000000002f8120c060000000000000002f8120be60000000000000002f8120bc80000000000000002f80e0ba80000000000000002f80e0b8a0000000000000002f80e0b6a0000000000000002f80a0b4c0000000000000002f80a0b2c0000000000000002f80a0b0e0000000000000002f8060aee0000000000000002f8060ad00000000000000002f8060ab00000000000000002f8020a920000000000000002f8020a720000000000000002f8020a540000000000000002f7fe0a340000000000000002f7fe0a160000000000000002f7fe09f60000000000000002f7fa09d80000000000000002f7fa09b80000000000000002f7fa099a0000000000000002f7f6097a0000000000000002f7f6095c0000000000000002f7f2093c0000000000000002f7f2091e0000000000000002f7f208fe0000000000000002f7ee08e00000000000000002f7ee08c00000000000000002f7ee08a20000000000000002f7ea08820000000000000002f7ea08640000000000000002f7ea08440000000000000002f7e608260000000000000002f7e608060000000000000002f7e607e80000000000000002f7e207c80000000000000002f7e207aa0000000000000002f7e2078a0000000000000002f7de076c0000000000000002f7de074c0000000000000002f7de072e0000000000000002f7da070e0000000000000002f7da06f00000000000000002f7da06d00,
  0x2f88616340000000000000002f88216140000000000000002f88215f60000000000000002f88215d60000000000000002f87e15b80000000000000002f87e15980000000000000002f87e157a0000000000000002f87a155a0000000000000002f87a153c0000000000000002f87a151c0000000000000002f87614fe0000000000000002f87614de0000000000000002f87614c00000000000000002f87214a00000000000000002f87214820000000000000002f87214620000000000000002f86e14440000000000000002f86e14240000000000000002f86e14040000000000000002f86a13e60000000000000002f86a13c60000000000000002f86a13a80000000000000002f86613880000000000000002f866136a0000000000000002f866134a0000000000000002f862132c0000000000000002f862130c0000000000000002f86212ee0000000000000002f85e12ce0000000000000002f85e12b00000000000000002f85e12900000000000000002f85a12720000000000000002f85a12520000000000000002f85a12340000000000000002f85612140000000000000002f85611f60000000000000002f85611d60000000000000002f85211b80000000000000002f85211980000000000000002f852117a0000000000000002f84e115a0000000000000002f84e113a0000000000000002f84e111c0000000000000002f84a10fc0000000000000002f84a10de0000000000000002f84a10be0000000000000002f84610a00000000000000002f84610800000000000000002f84610620000000000000002f84210420000000000000002f84210240000000000000002f84210040000000000000002f83e0fe60000000000000002f83e0fc60000000000000002f83e0fa80000000000000002f83a0f880000000000000002f83a0f6a0000000000000002f83a0f4a0000000000000002f8360f2c0000000000000002f8360f0c0000000000000002f8360eee0000000000000002f8320ece0000000000000002f8320eb00000000000000004f82e0e900,
  0x2f8da1dfa0000000000000002f8da1dda0000000000000002f8d61dbc0000000000000002f8d61d9c0000000000000002f8d61d7c0000000000000002f8d21d5e0000000000000002f8d21d3e0000000000000002f8d21d200000000000000002f8ce1d000000000000000002f8ce1ce20000000000000002f8ce1cc20000000000000002f8ca1ca40000000000000002f8ca1c840000000000000002f8ca1c640000000000000002f8c61c460000000000000002f8c61c260000000000000002f8c61c080000000000000002f8c21be80000000000000002f8c21bca0000000000000002f8c21baa0000000000000004f8be1b8c0000000000000002f8be1b6c0000000000000002f8be1b4e0000000000000002f8ba1b2e0000000000000002f8ba1b0e0000000000000002f8ba1af00000000000000002f8b61ad00000000000000002f8b61ab20000000000000002f8b61a920000000000000004f8b21a740000000000000002f8b21a540000000000000002f8b21a360000000000000002f8ae1a160000000000000002f8ae19f80000000000000002f8ae19d80000000000000004f8aa19ba0000000000000002f8aa199a0000000000000002f8aa197a0000000000000004f8a6195c0000000000000002f8a6193c0000000000000002f8a6191e0000000000000002f8a218fe0000000000000002f8a218e00000000000000002f8a218c00000000000000004f89e18a20000000000000002f89e18820000000000000002f89e18640000000000000002f89a18440000000000000002f89a18260000000000000002f89a18060000000000000002f89617e60000000000000002f89617c80000000000000002f89617a80000000000000002f892178a0000000000000002f892176a0000000000000002f892174c0000000000000002f88e172c0000000000000002f88e170e0000000000000002f88e16ee0000000000000002f88a16d00000000000000002f88a16b00000000000000002f88a16920000000000000002f88616720000000000000002f88616540,
  0x2f92e25c20000000000000002f92e25a20000000000000002f92e25820000000000000002f92a25640000000000000002f92a25440000000000000002f92a25260000000000000002f92625060000000000000002f92624e80000000000000002f92624c80000000000000002f92224a80000000000000002f922248a0000000000000002f922246a0000000000000002f91e244c0000000000000002f91e242c0000000000000002f91e240e0000000000000002f91a23ee0000000000000002f91a23ce0000000000000002f91a23b00000000000000002f91623900000000000000002f91623720000000000000002f91623520000000000000002f91223340000000000000002f91223140000000000000002f91222f60000000000000002f90e22d60000000000000002f90e22b60000000000000002f90e22980000000000000002f90a22780000000000000002f90a225a0000000000000002f90a223a0000000000000002f906221c0000000000000002f90621fc0000000000000002f90621dc0000000000000002f90221be0000000000000002f902219e0000000000000002f90221800000000000000002f8fe21600000000000000002f8fe21420000000000000002f8fe21220000000000000002f8fa21040000000000000002f8fa20e40000000000000002f8fa20c40000000000000002f8f620a60000000000000002f8f620860000000000000002f8f620680000000000000002f8f220480000000000000002f8f2202a0000000000000002f8f2200a0000000000000002f8ee1fea0000000000000002f8ee1fcc0000000000000002f8ee1fac0000000000000002f8ea1f8e0000000000000002f8ea1f6e0000000000000002f8ea1f500000000000000002f8e61f300000000000000002f8e61f120000000000000002f8e61ef20000000000000002f8e21ed20000000000000002f8e21eb40000000000000002f8e21e940000000000000002f8de1e760000000000000002f8de1e560000000000000002f8de1e380000000000000002f8da1e180,
  0x2f9822d8c0000000000000002f9822d6c0000000000000002f97e2d4e0000000000000002f97e2d2e0000000000000002f97e2d100000000000000002f97a2cf00000000000000002f97a2cd00000000000000002f97a2cb20000000000000002f9762c920000000000000002f9762c740000000000000002f9762c540000000000000002f9722c340000000000000002f9722c160000000000000002f9722bf60000000000000002f96e2bd80000000000000002f96e2bb80000000000000002f96e2b980000000000000002f96a2b7a0000000000000002f96a2b5a0000000000000002f96a2b3c0000000000000004f9662b1c0000000000000002f9662afe0000000000000002f9662ade0000000000000002f9662abe0000000000000002f9622aa00000000000000002f9622a800000000000000002f9622a620000000000000002f95e2a420000000000000002f95e2a220000000000000002f95e2a040000000000000002f95a29e40000000000000002f95a29c60000000000000002f95a29a60000000000000002f95629880000000000000002f95629680000000000000002f95629480000000000000002f952292a0000000000000002f952290a0000000000000002f95228ec0000000000000002f94e28cc0000000000000002f94e28ac0000000000000002f94e288e0000000000000002f94a286e0000000000000002f94a28500000000000000002f94a28300000000000000002f94628120000000000000002f94627f20000000000000002f94627d20000000000000002f94227b40000000000000002f94227940000000000000002f94227760000000000000002f93e27560000000000000002f93e27380000000000000002f93e27180000000000000002f93a26f80000000000000002f93a26da0000000000000002f93a26ba0000000000000002f936269c0000000000000002f936267c0000000000000002f936265c0000000000000002f932263e0000000000000002f932261e0000000000000002f93226000000000000000004f92e25e00,
  0x2f9d2354a000210c83e71b002f9d2352a00007ce80421a402f9d2350c1000000000000002f9d234fc0000000000000002f9ce34dc0000000000000002f9ce34bc0000000000000002f9ce349e0000000000000002f9ca347e0000000000000002f9ca34600000000000000002f9ca34400000000000000002f9c634200000000000000002f9c634020000000000000002f9c633e20000000000000002f9c233c20000000000000002f9c233a40000000000000002f9c233840000000000000002f9be33660000000000000002f9be33460000000000000002f9be33260000000000000002f9ba33080000000000000002f9ba32e80000000000000002f9ba32ca0000000000000002f9b632aa0000000000000002f9b6328a0000000000000002f9b6326c0000000000000004f9b2324c0000000000000002f9b2322e0000000000000002f9b2320e0000000000000002f9b231ee0000000000000002f9ae31d00000000000000002f9ae31b00000000000000002f9ae31920000000000000002f9aa31720000000000000002f9aa31520000000000000002f9aa31340000000000000002f9a631140000000000000002f9a630f60000000000000002f9a630d60000000000000002f9a230b60000000000000002f9a230980000000000000002f9a230780000000000000002f99e305a0000000000000002f99e303a0000000000000002f99e301a0000000000000002f99a2ffc0000000000000002f99a2fdc0000000000000002f99a2fbe0000000000000002f9962f9e0000000000000002f9962f7e0000000000000002f9962f600000000000000002f9922f400000000000000002f9922f220000000000000002f9922f020000000000000004f98e2ee20000000000000002f98e2ec40000000000000002f98e2ea40000000000000002f98e2e860000000000000002f98a2e660000000000000002f98a2e460000000000000002f98a2e280000000000000002f9862e080000000000000002f9862dea0000000000000002f9862dca0000000000000002f9822daa0,
  0x2fa263d1a0000000000000002fa223cfa0000000000000002fa223cdc0000000000000002fa223cbc0000000000000002fa1e3c9c0000000000000002fa1e3c7e0000000000000002fa1e3c5e0000000000000002fa1a3c3e0000000000000002fa1a3c200000000000000002fa1a3c000000000000000002fa163be00000000000000002fa163bc20000000000000002fa163ba20000000000000002fa163b840000000000000002fa123b640000000000000002fa123b440000000000000002fa123b260000000000000002fa0e3b060000000000000002fa0e3ae60000000000000002fa0e3ac80000000000000002fa0a3aa80000000000000002fa0a3a8a0000000000000002fa0a3a6a0000000000000002fa063a4a0000000000000002fa063a2c0000000000000002fa063a0c0000000000000002fa0239ec0000000000000002fa0239ce0000000000000002fa0239ae0000000000000002f9fe39900000000000000002f9fe39700000000000000002f9fe39500000000000000002f9fe39320000000000000002f9fa39120000000000000002f9fa38f40000000000000002f9fa38d40000000000000002f9f638b40000000000000002f9f638960000000000000002f9f638760000000000000002f9f238560000000000000002f9f238380000000000000002f9f238180000000000000002f9ee37fa0000000000000002f9ee37da0000000000000002f9ee37ba0000000000000002f9ea379c0000000000000002f9ea377c0000000000000002f9ea375c0000000000000002f9e6373e0000000000000002f9e6371e0000000000000002f9e637000000000000000002f9e236e00000000000000002f9e236c00000000000000002f9e236a20000000000000002f9e236820000000000000002f9de36640000000000000002f9de36440000000000000002f9de36240000000000000002f9da36060000000000000002f9da35e60000000000000002f9da35c60000000000000002f9d635a80000000000000002f9d635880000000000000002f9d6356a0,
  0x4fa7244de0000000000000002fa7244be0000000000000002fa72449e0000000000000002fa7244800000000000000002fa6e44600000000000000002fa6e44400000000000000002fa6e44220000000000000002fa6a44020000000000000002fa6a43e20000000000000002fa6a43c40000000000000002fa6643a400108fc9f4bcbc02fa6643840007d2f8423f3402fa6643661000000000000002fa6643540000000000000002fa6243360000000000000002fa6243160000000000000002fa6242f60000000000000002fa5e42d80000000000000002fa5e42b80000000000000002fa5e429a0000000000000002fa5a427a0000000000000002fa5a425a0000000000000002fa5a423c0000000000000002fa56421c0000000000000002fa5641fc0000000000000002fa5641de0000000000000002fa5641be0000000000000002fa52419e0000000000000002fa5241800000000000000002fa5241600000000000000002fa4e41400000000000000002fa4e41220000000000000002fa4e41020000000000000002fa4a40e40000000000000002fa4a40c40000000000000002fa4a40a40000000000000002fa4640860000000000000002fa4640660000000000000002fa4640460000000000000002fa4240280000000000000002fa4240080000000000000002fa423fe80000000000000002fa423fca0000000000000002fa3e3faa0000000000000002fa3e3f8a0000000000000002fa3e3f6c0000000000000002fa3a3f4c0000000000000002fa3a3f2e0000000000000002fa3a3f0e0000000000000002fa363eee0000000000000002fa363ed00000000000000002fa363eb00000000000000002fa323e900000000000000002fa323e720000000000000002fa323e520000000000000002fa2e3e320000000000000002fa2e3e140000000000000002fa2e3df40000000000000002fa2e3dd60000000000000002fa2a3db60000000000000002fa2a3d960000000000000002fa2a3d780000000000000002fa263d580000000000000002fa263d380,
  0x2fac24ca20000000000000002fac24c840000000000000002fac24c640000000000000002fabe4c440000000000000002fabe4c260000000000000002fabe4c060000000000000002faba4be60000000000000002faba4bc8000109481f552c02faba4ba800007d5804252402fab64b881000000000000002fab64b780000000000000002fab64b580000000000000002fab64b3a0000000000000002fab24b1a0000000000000002fab24afa0000000000000002fab24adc0000000000000002faae4abc0000000000000002faae4a9c0000000000000002faae4a7e0000000000000002faaa4a5e0000000000000002faaa4a3e0000000000000002faaa4a200000000000000004faa64a000000000000000002faa649e00000000000000002faa649c20000000000000002faa649a20000000000000002faa249820000000000000002faa249640000000000000002faa249440000000000000002fa9e49240000000000000002fa9e49060000000000000002fa9e48e60000000000000002fa9a48c60000000000000002fa9a48a80000000000000002fa9a48880000000000000004fa96486a0000000000000002fa96484a0000000000000002fa96482a0000000000000002fa96480c0000000000000002fa9247ec0000000000000002fa9247cc0000000000000002fa9247ae0000000000000002fa8e478e0000000000000002fa8e476e0000000000000002fa8e47500000000000000002fa8a47300000000000000002fa8a47100000000000000002fa8a46f20000000000000002fa8646d20000000000000002fa8646b20000000000000002fa8646940000000000000002fa8646740000000000000002fa8246540000000000000002fa8246360000000000000002fa8246160000000000000002fa7e45f60000000000000002fa7e45d80000000000000002fa7e45b80000000000000002fa7a45980000000000000002fa7a457a0000000000000002fa7a455a0000000000000002fa76453a0000000000000002fa76451c0000000000000002fa7644fc0,
  0x2fb12547a0000000000000002fb0e545a0000000000000002fb0e543a0000000000000002fb0e541c0000000000000002fb0a53fc0000000000000002fb0a53dc0000000000000002fb0a53be0000000000000002fb0a539e0000000000000002fb06537e0000000000000002fb0653600000000000000002fb0653400000000000000002fb0253200000000000000002fb0253020000000000000002fb0252e20000000000000002fafe52c20000000000000002fafe52a40000000000000002fafe52840000000000000004fafa52640000000000000002fafa52440000000000000002fafa52260000000000000002fafa52060000000000000002faf651e60000000000000002faf651c80000000000000002faf651a80000000000000002faf251880000000000000002faf2516a0000000000000002faf2514a0000000000000002faee512a0000000000000002faee510c0000000000000002faee50ec0000000000000002faee50cc0000000000000002faea50ae0000000000000002faea508e0000000000000002faea506e0000000000000002fae650500000000000000002fae650300000000000000002fae650100000000000000002fae24ff20000000000000002fae24fd20000000000000002fae24fb20000000000000004fade4f940000000000000002fade4f740000000000000002fade4f540000000000000002fade4f340000000000000002fada4f160000000000000002fada4ef60000000000000002fada4ed60000000000000002fad64eb80000000000000002fad64e980000000000000002fad64e780000000000000002fad24e5a0000000000000002fad24e3a0000000000000002fad24e1a0000000000000002fad24dfc0000000000000002face4ddc0000000000000002face4dbc0000000000000002face4d9e0000000000000002faca4d7e0000000000000002faca4d5e0000000000000002faca4d400000000000000002fac64d200000000000000002fac64d000000000000000002fac64ce20000000000000002fac24cc20,
  0x2fb5e5c440000000000000002fb5e5c240000000000000002fb5a5c060000000000000002fb5a5be60000000000000002fb5a5bc60000000000000002fb565ba80000000000000002fb565b880000000000000002fb565b680000000000000002fb525b4a0000000000000002fb525b2a0000000000000002fb525b0a0000000000000002fb525aea0000000000000002fb4e5acc0000000000000002fb4e5aac0000427807da2402fb4e5a8c0001f680109dac02fb4a5a6e1000000000000002fb4a5a5c0000000000000002fb4a5a3e0000000000000002fb4a5a1e0000000000000002fb4659fe0000000000000002fb4659de0000000000000002fb4659c00000000000000002fb4259a00000000000000002fb4259800000000000000002fb4259620000000000000002fb3e59420000000000000002fb3e59220000000000000002fb3e59040000000000000002fb3e58e40000000000000002fb3a58c40000000000000002fb3a58a40000000000000002fb3a58860000000000000002fb3658660000000000000002fb3658460000000000000002fb3658280000000000000002fb3258080000000000000002fb3257e80000000000000002fb3257ca0000000000000002fb3257aa0000000000000002fb2e578a0000000000000002fb2e576a0000000000000002fb2e574c0000000000000002fb2a572c0000000000000002fb2a570c0000000000000002fb2a56ee0000000000000002fb2656ce0000000000000002fb2656ae0000000000000002fb2656900000000000000002fb2656700000000000000002fb2256500000000000000002fb2256320000000000000002fb2256120000000000000002fb1e55f20000000000000002fb1e55d20000000000000002fb1e55b40000000000000002fb1a55940000000000000002fb1a55740000000000000002fb1a55560000000000000004fb1655360000000000000002fb1655160000000000000002fb1654f80000000000000002fb1654d80000000000000002fb1254b80000000000000002fb12549a0,
  0x2fbaa64200000000000000002fbaa64000000000000000002fba663e20000000000000002fba663c20000000000000002fba663a20000000000000002fba263820000000000000002fba263640000000000000002fba263440000000000000002fba263240000000000000002fb9e63060000000000000002fb9e62e60000000000000002fb9e62c60000000000000002fb9a62a60000000000000002fb9a62880000000000000002fb9a62680000000000000002fb9662480000000000000002fb9662280000000000000002fb96620a0000000000000002fb9661ea0000000000000002fb9261ca0000000000000002fb9261ac0000000000000002fb92618c0000000000000002fb8e616c0000000000000002fb8e614c0000000000000002fb8e612e0000000000000004fb8a610e0000000000000002fb8a60ee0000000000000002fb8a60d00000000000000002fb8a60b00000000000000002fb8660900000000000000002fb8660700000000000000002fb8660520000000000000002fb8260320000000000000002fb8260120000000000000002fb825ff40000000000000002fb825fd40000000000000002fb7e5fb40000000000000002fb7e5f940000000000000002fb7e5f760000000000000002fb7a5f560000000000000002fb7a5f360000000000000002fb7a5f180000000000000002fb765ef80000000000000002fb765ed80000000000000002fb765eb80000000000000002fb765e9a0000000000000002fb725e7a0000000000000002fb725e5a0000000000000002fb725e3c0000000000000002fb6e5e1c0000000000000002fb6e5dfc0000000000000002fb6e5ddc0000000000000002fb6a5dbe0000000000000002fb6a5d9e0000000000000002fb6a5d7e0000000000000002fb6a5d600000000000000002fb665d400000000000000002fb665d200000000000000002fb665d000000000000000002fb625ce20000000000000002fb625cc20000000000000002fb625ca20000000000000002fb5e5c840000000000000002fb5e5c640,
  0x2fbf66bfe0000000000000004fbf26bde0000000000000002fbf26bc00000000000000002fbf26ba00000000000000002fbf26b800000000000000002fbee6b600000000000000002fbee6b420000000000000002fbee6b220000000000000002fbea6b020000000000000002fbea6ae20000000000000002fbea6ac40000000000000002fbea6aa40000000000000002fbe66a840000000000000002fbe66a640000000000000002fbe66a460000000000000002fbe26a260000000000000002fbe26a060000000000000002fbe269e80000000000000002fbe269c80000000000000002fbde69a80000000000000002fbde69880000000000000002fbde696a0000000000000002fbda694a0000000000000002fbda692a0000000000000002fbda690a0000000000000002fbd668ec0000000000000002fbd668cc0000000000000002fbd668ac0000000000000002fbd6688c0000000000000002fbd2686e0000000000000002fbd2684e0000000000000002fbd2682e0000000000000002fbce680e0000000000000002fbce67f00000000000000002fbce67d00000000000000004fbca67b00000000000000002fbca67920000000000000002fbca67720000000000000002fbca67520000000000000002fbc667320000000000000002fbc667140000000000000002fbc666f40000000000000002fbc266d40000000000000002fbc266b40000000000000002fbc266960000000000000002fbc266760000000000000002fbbe66560000000000000002fbbe66360000000000000002fbbe66180000000000000002fbba65f80000000000000002fbba65d80000000000000002fbba65ba0000000000000004fbb6659a0000000000000002fbb6657a0000000000000002fbb6655a0000000000000002fbb6653c0000000000000002fbb2651c0000000000000002fbb264fc0000000000000002fbb264dc0000000000000002fbae64be0000000000000002fbae649e0000000000000002fbae647e0000000000000002fbae64600000000000000002fbaa64400,
  0x2fc3e73ca0000000000000002fc3e73ac0000000000000002fc3e738c0000000000000002fc3a736c0000000000000002fc3a734c0000000000000002fc3a732e0000000000000002fc3a730e0000000000000002fc3672ee0000000000000002fc3672ce0000000000000002fc3672b00000000000000002fc3272900000000000000002fc3272700000000000000002fc3272500000000000000002fc2e72300000000000000002fc2e72120000000000000002fc2e71f20000000000000002fc2e71d20000000000000002fc2a71b20000000000000002fc2a71940000000000000002fc2a71740000000000000002fc2671540000000000000002fc2671340000000000000002fc2671160000000000000002fc2670f60000000000000002fc2270d60000000000000002fc2270b60000000000000002fc2270980000000000000002fc1e70780000000000000002fc1e70580000000000000002fc1e70380000000000000002fc1e701a0000000000000002fc1a6ffa0000000000000002fc1a6fda0000000000000002fc1a6fba0000000000000002fc166f9c0000000000000002fc166f7c0000000000000002fc166f5c0000000000000004fc126f3c0000000000000002fc126f1e00005ba80fc0a802fc126efe0001f8100b74ac02fc126ede2000000000000002fc126ed20000000000000002fc0e6eb40000000000000002fc0e6e940000000000000002fc0e6e740000000000000002fc0a6e540000000000000002fc0a6e360000000000000002fc0a6e160000000000000002fc066df60000000000000002fc066dd60000000000000002fc066db80000000000000002fc066d980000000000000002fc026d780000000000000002fc026d580000000000000002fc026d3a0000000000000002fbfe6d1a0000000000000002fbfe6cfa0000000000000002fbfe6cda0000000000000002fbfe6cbc0000000000000002fbfa6c9c0000000000000002fbfa6c7c0000000000000002fbfa6c5c0000000000000002fbf66c3e0000000000000002fbf66c1e0,
  0x2fc8a7bae0000000000000002fc867b8e0000000000000002fc867b6e0000000000000002fc867b4e0000000000000002fc867b300000000000000002fc827b100000000000000002fc827af00000000000000002fc827ad00000000000000002fc7e7ab20000000000000002fc7e7a920000000000000002fc7e7a720000000000000002fc7e7a520000000000000002fc7a7a320000000000000002fc7a7a140000000000000002fc7a79f40000000000000002fc7679d40000000000000002fc7679b40000000000000002fc7679960000000000000002fc7679760000000000000002fc7279560000000000000002fc7279360000000000000002fc7279160000000000000002fc6e78f80000000000000002fc6e78d80000000000000002fc6e78b80000000000000002fc6e78980000000000000002fc6a787a0000000000000002fc6a785a0000000000000002fc6a783a0000000000000002fc66781a0000000000000002fc6677fc0000000000000002fc6677dc0000000000000002fc6677bc0000000000000002fc62779c0000000000000002fc62777c0000000000000002fc62775e0000000000000002fc5e773e0000000000000002fc5e771e0000000000000002fc5e76fe0000000000000004fc5a76e00000000000000002fc5a76c00000000000000002fc5a76a00000000000000002fc5a76800000000000000002fc5676600000000000000002fc5676420000000000000002fc5676220000000000000002fc5276020000000000000002fc5275e20000000000000002fc5275c40000000000000002fc5275a40000000000000002fc4e75840000000000000002fc4e75640000000000000002fc4e75460000000000000002fc4a75260000000000000002fc4a75060000000000000002fc4a74e60000000000000002fc4a74c80000000000000002fc4674a80000000000000002fc4674880000000000000002fc4674680000000000000002fc4274480000000000000002fc42742a0000000000000002fc42740a0000000000000002fc4273ea0,
  0x2fcd283920000000000000002fcd283740000000000000002fcce83540000000000000002fcce83340000000000000002fcce83140000000000000002fcce82f40000000000000002fcca82d60000000000000002fcca82b60000000000000002fcca82960000000000000002fcc682760000000000000002fcc682560000000000000002fcc682380000000000000002fcc682180000000000000002fcc281f80000000000000002fcc281d80000000000000002fcc281b80000000000000002fcbe819a0000000000000002fcbe817a0000000000000002fcbe815a0000000000000002fcbe813a0000000000000002fcba811a0000000000000002fcba80fc0000000000000002fcba80dc0000000000000002fcb680bc0000000000000002fcb6809c0000000000000002fcb6807c0000000000000002fcb6805e0000000000000002fcb2803e0000000000000002fcb2801e0000000000000002fcb27ffe0000000000000002fcae7fe00000000000000002fcae7fc00000000000000002fcae7fa00000000000000002fcae7f800000000000000002fcaa7f600000000000000002fcaa7f420000000000000002fcaa7f220000000000000002fca67f020000000000000002fca67ee20000000000000002fca67ec20000000000000002fca67ea40000000000000002fca27e840000000000000002fca27e640000000000000002fca27e440000000000000002fc9e7e240000000000000002fc9e7e060000000000000002fc9e7de60000000000000002fc9e7dc60000000000000002fc9a7da60000000000000002fc9a7d880000000000000002fc9a7d680000000000000002fc967d480000000000000002fc967d280000000000000002fc967d080000000000000002fc967cea0000000000000002fc927cca0000000000000002fc927caa0000000000000002fc927c8a0000000000000002fc8e7c6c0000000000000002fc8e7c4c0000000000000002fc8e7c2c0000000000000002fc8e7c0c0000000000000002fc8a7bec0000000000000002fc8a7bce0,
  0x2fd1a8b7a0000000000000002fd1a8b5a0000000000000002fd168b3a0000000000000002fd168b1a0000000000000002fd168afc0000000000000002fd168adc0000000000000002fd128abc0000000000000002fd128a9c0000000000000002fd128a7c0000000000000002fd0e8a5e0000000000000002fd0e8a3e0000000000000002fd0e8a1e0000000000000002fd0e89fe0000000000000002fd0a89de0000000000000002fd0a89be0000000000000002fd0a89a00000000000000002fd0689800000000000000002fd0689600000000000000002fd0689400000000000000002fd0689200000000000000002fd0289020000000000000002fd0288e20000000000000002fd0288c20000000000000002fd0288a20000000000000002fcfe88820000000000000002fcfe88640000000000000002fcfe88440000000000000002fcfa88240000000000000002fcfa88040000000000000002fcfa87e40000000000000002fcfa87c60000000000000002fcf687a60000000000000002fcf687860000000000000002fcf687660000000000000002fcf287460000000000000002fcf287280000000000000002fcf287080000000000000002fcf286e80000000000000002fcee86c80000000000000002fcee86a80000000000000002fcee868a0000000000000002fcea866a0000000000000002fcea864a0000000000000002fcea862a0000000000000002fcea860a0000000000000002fce685ec0000000000000002fce685cc0000000000000002fce685ac0000000000000002fce2858c0000000000000002fce2856c0000000000000002fce2854e0000000000000002fce2852e0000000000000002fcde850e0000000000000002fcde84ee0000000000000002fcde84ce0000000000000004fcda84b00000000000000002fcda84900000000000000002fcda84700000000000000002fcda84500000000000000002fcd684300000000000000002fcd684120000000000000002fcd683f20000000000000002fcd683d20000000000000002fcd283b20,
  0x2fd6293540000000000000002fd5e93340000000000000002fd5e93140000000000000002fd5e92f60000000000000002fd5e92d60000000000000002fd5a92b60000000000000002fd5a92960000000000000002fd5a92760000000000000002fd5692560000000000000002fd5692380000000000000002fd5692180000000000000002fd5691f80000000000000002fd5291d80000000000000002fd5291b80000000000000002fd529198000085f00fd3a802fd52917a0001fa7810bdac02fd4e915a1000000000000002fd4e91480000000000000002fd4e912a0000000000000002fd4e910a0000000000000002fd4a90ea0000000000000002fd4a90ca0000000000000002fd4a90aa0000000000000002fd46908a0000000000000002fd46906c0000000000000002fd46904c0000000000000002fd46902c0000000000000002fd42900c0000000000000002fd428fec0000000000000002fd428fce0000000000000002fd3e8fae0000000000000002fd3e8f8e0000000000000002fd3e8f6e0000000000000002fd3e8f4e0000000000000002fd3a8f2e0000000000000002fd3a8f100000000000000002fd3a8ef00000000000000002fd3a8ed00000000000000002fd368eb00000000000000002fd368e900000000000000002fd368e700000000000000002fd328e520000000000000002fd328e320000000000000002fd328e120000000000000002fd328df20000000000000002fd2e8dd20000000000000002fd2e8db40000000000000002fd2e8d940000000000000002fd2a8d740000000000000002fd2a8d540000000000000002fd2a8d340000000000000002fd2a8d140000000000000002fd268cf60000000000000002fd268cd60000000000000002fd268cb60000000000000004fd228c960000000000000002fd228c760000000000000002fd228c580000000000000002fd228c380000000000000002fd1e8c180000000000000002fd1e8bf80000000000000002fd1e8bd80000000000000002fd1e8bba0000000000000002fd1a8b9a0,
  0x2fda69b400000000000000002fda69b200000000000000002fda69b000000000000000002fda29ae00000000000000002fda29ac00000000000000002fda29aa20000000000000002fda29a820000000000000002fd9e9a620000000000000002fd9e9a420000000000000002fd9e9a220000000000000002fd9e9a020000000000000002fd9a99e20000000000000002fd9a99c40000000000000002fd9a99a40000000000000002fd9699840000000000000002fd9699640000000000000002fd9699440000000000000002fd9699240000000000000002fd9299060000000000000002fd9298e60000000000000002fd9298c60000000000000002fd9298a60000000000000002fd8e98860000000000000002fd8e98660000000000000002fd8e98480000000000000002fd8a98280000000000000002fd8a98080000000000000002fd8a97e80000000000000002fd8a97c80000000000000002fd8697a80000000000000002fd8697880000000000000002fd86976a0000000000000002fd86974a0000000000000002fd82972a0000000000000002fd82970a0000000000000002fd8296ea0000000000000002fd7e96ca0000000000000002fd7e96ac0000000000000002fd7e968c0000000000000002fd7e966c0000000000000002fd7a964c0000000000000002fd7a962c0000000000000002fd7a960c0000000000000004fd7695ee0000000000000002fd7695ce0000000000000002fd7695ae0000000000000002fd76958e0000000000000002fd72956e0000000000000002fd72954e0000000000000002fd7295300000000000000002fd7295100000000000000002fd6e94f00000000000000002fd6e94d00000000000000002fd6e94b00000000000000002fd6a94900000000000000002fd6a94720000000000000002fd6a94520000000000000002fd6a94320000000000000002fd6694120000000000000002fd6693f20000000000000002fd6693d20000000000000002fd6693b40000000000000002fd6293940000000000000002fd6293740,
  0x2fdeea32e0000000000000004fdeaa30e0000000000000002fdeaa2ee0000000000000002fdeaa2ce0000000000000002fdeaa2ae0000000000000002fde6a28e0000000000000002fde6a26e0000000000000002fde6a2500000000000000002fde6a2300000000000000002fde2a2100000000000000002fde2a1f00000000000000002fde2a1d00000000000000004fddea1b00000000000000002fddea1900000000000000002fddea1720000000000000002fddea1520000000000000002fddaa1320000000000000002fddaa1120000000000000002fddaa0f20000000000000002fddaa0d20000000000000002fdd6a0b20000000000000002fdd6a0940000000000000002fdd6a0740000000000000002fdd6a0540000000000000002fdd2a0340000000000000002fdd2a0140000000000000002fdd29ff40000000000000002fdce9fd40000000000000002fdce9fb60000000000000002fdce9f960000000000000002fdce9f760000000000000002fdca9f560000000000000002fdca9f360000000000000002fdca9f160000000000000002fdca9ef60000000000000002fdc69ed80000000000000002fdc69eb80000000000000002fdc69e980000000000000002fdc29e780000000000000002fdc29e580000000000000002fdc29e380000000000000002fdc29e180000000000000002fdbe9dfa0000000000000002fdbe9dda0000000000000002fdbe9dba0000000000000002fdbe9d9a0000000000000002fdba9d7a0000000000000002fdba9d5a0000000000000002fdba9d3a0000000000000002fdb69d1c0000000000000002fdb69cfc0000000000000002fdb69cdc0000000000000002fdb69cbc0000000000000002fdb29c9c0000000000000002fdb29c7c0000000000000002fdb29c5c0000000000000002fdb29c3e0000000000000002fdae9c1e0000000000000002fdae9bfe0000000000000002fdae9bde0000000000000002fdaa9bbe0000000000000002fdaa9b9e0000000000000002fdaa9b800000000000000002fdaa9b600,
  0x2fe32ab0e0000000000000002fe32aaee0000000000000002fe2eaace0000000000000002fe2eaaae0000000000000002fe2eaa8e0000000000000002fe2eaa700000000000000002fe2aaa500000000000000002fe2aaa300000000000000002fe2aaa100000000000000002fe26a9f00000000000000002fe26a9d00000000000000002fe26a9b000010cb81fc1ac02fe26a9900000fe100865a802fe22a9721000000000000002fe22a9600000000000000002fe22a9400000000000000002fe22a9200000000000000002fe1ea9020000000000000002fe1ea8e20000000000000002fe1ea8c20000000000000002fe1ea8a20000000000000002fe1aa8820000000000000002fe1aa8620000000000000002fe1aa8420000000000000002fe1aa8220000000000000002fe16a8040000000000000002fe16a7e40000000000000002fe16a7c40000000000000004fe12a7a40000000000000002fe12a7840000000000000002fe12a7640000000000000002fe12a7440000000000000002fe0ea7240000000000000002fe0ea7060000000000000002fe0ea6e60000000000000002fe0ea6c60000000000000002fe0aa6a60000000000000002fe0aa6860000000000000002fe0aa6660000000000000002fe0aa6460000000000000002fe06a6260000000000000002fe06a6080000000000000002fe06a5e80000000000000002fe02a5c80000000000000002fe02a5a80000000000000002fe02a5880000000000000002fe02a5680000000000000002fdfea5480000000000000002fdfea5280000000000000002fdfea50a0000000000000002fdfea4ea0000000000000002fdfaa4ca0000000000000002fdfaa4aa0000000000000002fdfaa48a0000000000000002fdf6a46a0000000000000002fdf6a44a0000000000000002fdf6a42c0000000000000002fdf6a40c0000000000000002fdf2a3ec0000000000000002fdf2a3cc0000000000000002fdf2a3ac0000000000000002fdf2a38c0000000000000002fdeea36c0000000000000002fdeea34c0,
  0x2fe76b3000000000000000002fe76b2e00000000000000002fe72b2c00000000000000002fe72b2a00000000000000002fe72b2800000000000000002fe72b2620000000000000002fe6eb2420000000000000002fe6eb2220000000000000002fe6eb2020000000000000002fe6eb1e20000000000000002fe6ab1c20000000000000002fe6ab1a20000000000000002fe6ab1820000000000000002fe6ab1620000000000000002fe66b1420000000000000002fe66b1240000000000000002fe66b1040000000000000002fe62b0e40000000000000002fe62b0c40000000000000002fe62b0a40000000000000002fe62b0840000000000000002fe5eb0640000000000000002fe5eb0440000000000000002fe5eb0240000000000000002fe5eb0060000000000000002fe5aafe60000000000000002fe5aafc60000000000000002fe5aafa60000000000000002fe5aaf860000000000000002fe56af660000000000000002fe56af460000000000000002fe56af260000000000000002fe52af060000000000000002fe52aee80000000000000002fe52aec80000000000000002fe52aea80000000000000002fe4eae880000000000000002fe4eae680000000000000002fe4eae480000000000000002fe4eae280000000000000002fe4aae080000000000000002fe4aade80000000000000002fe4aadc80000000000000002fe4aadaa0000000000000002fe46ad8a0000000000000002fe46ad6a0000000000000002fe46ad4a0000000000000002fe42ad2a0000000000000002fe42ad0a0000000000000002fe42acea0000000000000002fe42acca0000000000000002fe3eacac0000000000000002fe3eac8c0000000000000002fe3eac6c0000000000000002fe3eac4c0000000000000002fe3aac2c0000000000000002fe3aac0c0000000000000002fe3aabec0000000000000004fe36abcc0000000000000002fe36abac0000000000000002fe36ab8e0000000000000002fe36ab6e0000000000000002fe32ab4e0000000000000002fe32ab2e0,
  0x2febabaf40000000000000002febabad40000000000000002feb6bab40000000000000002feb6ba940000000000000002feb6ba760000000000000002feb6ba560000000000000002feb2ba360000000000000002feb2ba160000000000000002feb2b9f60000000000000002feb2b9d60000000000000002feaeb9b60000000000000002feaeb9960000000000000002feaeb9760000000000000002feaab9560000000000000002feaab9360000000000000002feaab9160000000000000002feaab8f80000000000000002fea6b8d80000000000000002fea6b8b80000000000000002fea6b8980000000000000002fea6b8780000000000000002fea2b8580000000000000002fea2b8380000000000000002fea2b8180000000000000002fea2b7f80000000000000002fe9eb7d80000000000000002fe9eb7b80000000000000002fe9eb79a0000000000000002fe9eb77a0000000000000002fe9ab75a0000000000000002fe9ab73a0000000000000002fe9ab71a0000000000000002fe96b6fa0000000000000002fe96b6da0000000000000002fe96b6ba0000000000000002fe96b69a0000000000000002fe92b67a0000000000000002fe92b65a0000000000000002fe92b63c0000000000000002fe92b61c0000000000000002fe8eb5fc0000000000000002fe8eb5dc0000000000000002fe8eb5bc0000000000000002fe8eb59c0000000000000002fe8ab57c0000000000000002fe8ab55c0000000000000002fe8ab53c0000000000000004fe86b51c0000000000000002fe86b4fc0000000000000002fe86b4de0000000000000002fe86b4be0000000000000002fe82b49e0000000000000002fe82b47e0000000000000002fe82b45e0000000000000002fe82b43e0000000000000002fe7eb41e0000000000000002fe7eb3fe0000000000000002fe7eb3de0000000000000002fe7eb3be0000000000000002fe7ab3a00000000000000002fe7ab3800000000000000002fe7ab3600000000000000002fe7ab3400000000000000002fe76b3200,
  0x2fefec2ea0000000000000002fefac2ca0000000000000002fefac2ac0000000000000002fefac28c0000000000000002fefac26c0000000000000002fef6c24c0000000000000002fef6c22c0000000000000002fef6c20c0000000000000002fef6c1ec0000000000000002fef2c1cc0000000000000002fef2c1ac0000000000000002fef2c18c0000000000000004feeec16c0000000000000002feeec14c0000000000000002feeec12c0000000000000002feeec10c0000000000000002feeac0ec0000000000000002feeac0ce0000000000000002feeac0ae0000000000000002feeac08e0000000000000002fee6c06e0000000000000002fee6c04e0000000000000002fee6c02e0000000000000002fee6c00e0000000000000002fee2bfee0000000000000002fee2bfce0000000000000002fee2bfae0000000000000002fee2bf8e0000000000000002fedebf6e0000000000000002fedebf4e0000000000000002fedebf2e0000000000000002fedebf100000000000000002fedabef00000000000000002fedabed00000000000000002fedabeb00000000000000004fed6be900000000000000002fed6be700000000000000002fed6be500000000000000002fed6be300000000000000002fed2be100000000000000002fed2bdf00000000000000002fed2bdd00000000000000002fed2bdb00000000000000002fecebd900000000000000002fecebd720000000000000002fecebd520000000000000002fecebd320000000000000002fecabd120000000000000002fecabcf20000000000000002fecabcd20000000000000002fecabcb20000000000000002fec6bc920000000000000002fec6bc720000000000000002fec6bc520000000000000002fec6bc320000000000000002fec2bc120000000000000002fec2bbf40000000000000002fec2bbd40000000000000002febebbb40000000000000002febebb940000000000000002febebb740000000000000002febebb540000000000000002febabb340000000000000002febabb140,
  0x2ff3ecae40000000000000002ff3ecac40000000000000002ff3ecaa40000000000000002ff3aca840000000000000002ff3aca640000000000000002ff3aca440000000000000002ff3aca240000000000000002ff36ca040000000000000002ff36c9e40000000000000002ff36c9c40000000000000002ff36c9a40000000000000002ff32c9840000000000000002ff32c9640000000000000002ff32c9440000000000000002ff32c9240000000000000002ff2ec9040000000000000002ff2ec8e60000000000000002ff2ec8c60000000000000002ff2ec8a60000000000000002ff2ac8860000000000000002ff2ac8660000000000000002ff2ac8460000000000000002ff2ac8260000000000000002ff26c8060000000000000002ff26c7e60000000000000002ff26c7c60000000000000002ff22c7a60000000000000002ff22c7860000000000000002ff22c7660000000000000002ff22c7460000000000000002ff1ec7260000000000000002ff1ec7060000000000000002ff1ec6e60000000000000002ff1ec6c60000000000000002ff1ac6a80000000000000002ff1ac6880000000000000002ff1ac6680000000000000002ff1ac6480000000000000002ff16c6280000000000000002ff16c6080000000000000002ff16c5e80000000000000002ff16c5c80000000000000002ff12c5a80000000000000002ff12c5880000000000000002ff12c5680000000000000002ff12c5480000000000000002ff0ec5280000000000000002ff0ec5080000000000000002ff0ec4e80000000000000002ff0ec4c80000000000000002ff0ac4a80000000000000002ff0ac48a0000000000000002ff0ac46a0000000000000004ff06c44a0000000000000002ff06c42a0000000000000002ff06c40a0000000000000002ff06c3ea0000000000000002ff02c3ca0000000000000002ff02c3aa0000000000000002ff02c38a0000000000000002ff02c36a0000000000000002fefec34a0000000000000002fefec32a0000000000000002fefec30a0,
  0x2ff7ed2ce0000000000000002ff7ed2b00000000000000002ff7ed2900000000000000002ff7ed2700000000000000002ff7ad2500000000000000002ff7ad2300000000000000002ff7ad2100000000000000002ff7ad1f000087058ff653802ff76d1d00007fb284382b402ff76d1b01000000000000002ff76d19e0000000000000002ff76d17e0000000000000002ff76d15e0000000000000002ff72d13e0000000000000002ff72d1200000000000000002ff72d1000000000000000002ff72d0e00000000000000002ff6ed0c00000000000000002ff6ed0a00000000000000002ff6ed0800000000000000004ff6ad0600000000000000002ff6ad0400000000000000002ff6ad0200000000000000002ff6ad0000000000000000002ff66cfe00000000000000002ff66cfc00000000000000002ff66cfa00000000000000002ff66cf800000000000000002ff62cf600000000000000002ff62cf400000000000000002ff62cf200000000000000002ff62cf000000000000000002ff5ecee00000000000000002ff5ecec00000000000000002ff5ecea00000000000000002ff5ece800000000000000002ff5ace600000000000000002ff5ace400000000000000002ff5ace220000000000000002ff5ace020000000000000002ff56cde20000000000000002ff56cdc20000000000000002ff56cda20000000000000002ff56cd820000000000000002ff52cd620000000000000002ff52cd420000000000000002ff52cd220000000000000002ff52cd020000000000000002ff4ecce20000000000000002ff4eccc20000000000000002ff4ecca20000000000000002ff4ecc820000000000000002ff4acc620000000000000002ff4acc420000000000000002ff4acc220000000000000004ff46cc020000000000000002ff46cbe20000000000000002ff46cbc20000000000000002ff46cba20000000000000002ff42cb820000000000000002ff42cb640000000000000002ff42cb440000000000000002ff42cb240000000000000002ff3ecb040,
  0x2ffc2dabc0000000000000002ffbeda9c0000000000000002ffbeda7c0000000000000002ffbeda5c0000000000000002ffbeda3c0000000000000002ffbada1c0000000000000002ffbad9fc0000000000000002ffbad9dc0000000000000002ffbad9bc0000000000000002ffb6d99c0000000000000002ffb6d97c0000000000000002ffb6d95e0000000000000002ffb6d93e0000000000000002ffb2d91e0000000000000002ffb2d8fe0000000000000002ffb2d8de0000000000000002ffb2d8be000087280ffaa802ffaed89e0001ff5010e4ac02ffaed87e1000000000000002ffaed86c0000000000000002ffaed84c0000000000000002ffaad82c0000000000000002ffaad80c0000000000000002ffaad7ec0000000000000002ffaad7cc0000000000000002ffa6d7ac0000000000000002ffa6d78c0000000000000002ffa6d76c0000000000000002ffa6d74c0000000000000002ffa2d72c0000000000000002ffa2d70c0000000000000002ffa2d6ec0000000000000002ffa2d6ce0000000000000002ff9ed6ae0000000000000002ff9ed68e0000000000000002ff9ed66e0000000000000002ff9ed64e0000000000000002ff9ad62e0000000000000002ff9ad60e0000000000000002ff9ad5ee0000000000000002ff9ad5ce0000000000000002ff96d5ae0000000000000002ff96d58e0000000000000002ff96d56e0000000000000002ff96d54e0000000000000002ff92d52e0000000000000002ff92d50e0000000000000002ff92d4ee0000000000000002ff92d4ce0000000000000002ff8ed4ae0000000000000002ff8ed48e0000000000000002ff8ed46e0000000000000002ff8ed44e0000000000000002ff8ad42e0000000000000002ff8ad40e0000000000000002ff8ad3ee0000000000000004ff86d3ce0000000000000002ff86d3ae0000000000000002ff86d38e0000000000000002ff86d36e0000000000000002ff82d34e0000000000000002ff82d32e0000000000000002ff82d30e0000000000000002ff82d2ee0,
  0x30002e2bc0000000000000002fffee29c0000000000000002fffee27c0000000000000002fffee25c0000000000000002fffee23c0000000000000002fffae21c0000000000000002fffae1fc0000000000000002fffae1dc0000000000000002fffae1bc0000000000000002fff6e19c0000000000000002fff6e17c0000000000000002fff6e15c0000000000000002fff6e13c0000000000000002fff2e11c0000000000000002fff2e0fc0000000000000002fff2e0dc0000000000000002fff2e0bc0000000000000002ffeee09c0000000000000002ffeee07c0000000000000002ffeee05c0000000000000002ffeee03c0000000000000002ffeae01c0000000000000002ffeadffc0000000000000002ffeadfdc0000000000000002ffeadfbc0000000000000002ffe6df9c0000000000000002ffe6df7c0000000000000002ffe6df5c0000000000000002ffe6df3c0000000000000002ffe2df1c0000000000000002ffe2defc0000000000000002ffe2dedc0000000000000002ffe2debc0000000000000002ffdede9c0000000000000002ffdede7c0000000000000002ffdede5c0000000000000002ffdede3c0000000000000002ffdade1c0000000000000002ffdaddfc0000000000000002ffdadddc0000000000000002ffdaddbc0000000000000002ffd6dd9c0000000000000002ffd6dd7c0000000000000002ffd6dd5c0000000000000002ffd6dd3c0000000000000002ffd2dd1c0000000000000002ffd2dcfc0000000000000002ffd2dcdc0000000000000002ffd2dcbc0000000000000002ffcedc9c0000000000000002ffcedc7c0000000000000002ffcedc5c0000000000000002ffcedc3c0000000000000002ffcadc1c0000000000000002ffcadbfc0000000000000002ffcadbdc0000000000000002ffcadbbc0000000000000002ffc6db9c0000000000000002ffc6db7c0000000000000002ffc6db5c0000000000000002ffc6db3c0000000000000002ffc2db1c0000000000000002ffc2dafc0000000000000002ffc2dadc0,
  0x80000084030006e33f20000000000000030006e33c00000000000000030002e31c00000000000000030002e2fc00000000000000030002e2dc0]


/-- The verifier stops when the multiplier list ends. The unused high
positions of the last packed word are zero. -/
def codes : List Nat := certWords.flatMap (digits 79228162514264337593543950336 64)

theorem checked : verify start (A279609Product.multipliers.drop 2) codes = true := by
  decide +kernel

end A279609Replay

namespace A279609Replay
open Real A279609Certificate

theorem div_bounds (m n : ℕ) (hn : 0 < n) :
    ((m/n : ℕ) : ℝ) ≤ (m:ℝ)/n ∧ (m:ℝ)/n ≤ ((m/n : ℕ) : ℝ) + 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · apply (le_div_iff₀ hn').mpr
    exact_mod_cast Nat.div_mul_le_self m n
  · apply (div_le_iff₀ hn').mpr
    have := Nat.mod_lt m hn
    have := Nat.mod_add_div m n
    have h : m ≤ (m / n + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m/n)]
      omega
    exact_mod_cast h

private def hBlock : ℕ → ℕ → ℕ
  | 0, b => 1000000000000 / (b+1)
  | d+1, b => hBlock d b + hBlock d (b + 2^d)

private theorem hBlock_spec (d b : ℕ) :
    (hBlock d b : ℝ) ≤ 1000000000000 * ((harmonic (b+2^d):ℝ) - harmonic b) ∧
    1000000000000 * ((harmonic (b+2^d):ℝ) - harmonic b) ≤ (hBlock d b:ℝ) + 2^d := by
  induction d generalizing b with
  | zero =>
    rw [hBlock, pow_zero, pow_zero, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      add_sub_cancel_left, ← div_eq_mul_inv]
    simpa only [Nat.cast_ofNat] using div_bounds 1000000000000 (b+1) (Nat.succ_pos b)
  | succ d ih =>
    obtain ⟨h1,h2⟩ := ih b
    obtain ⟨h3,h4⟩ := ih (b+2^d)
    have he : b + 2^(d+1) = b + 2^d + 2^d := by rw [pow_succ]; omega
    rw [he, hBlock, Nat.cast_add, pow_succ]
    constructor <;> linarith only [h1,h2,h3,h4]

private theorem hTotal : hBlock 14 0 = 10281306702051 := by decide +kernel

theorem gamma_bounds : (57718:ℝ)/100000 ≤ eulerMascheroniConstant ∧
    eulerMascheroniConstant ≤ 57725/100000 := by
  have h := hBlock_spec 14 0
  rw [hTotal] at h
  norm_num only [Nat.cast_ofNat, harmonic_zero, Rat.cast_zero, sub_zero, Nat.zero_add] at h
  have hlog : log (16384:ℝ) = 14 * log 2 := by
    rw [show (16384:ℝ) = 2^14 by norm_num, log_pow]
    norm_num
  have ho := offset_bounds (by decide : 0 < 16384)
  norm_num only [Nat.cast_ofNat, hlog] at ho
  constructor <;> linarith only [ho.1, ho.2, h.1, h.2, log_two_gt_d9, log_two_lt_d9]

theorem exp_gamma_bounds :
    (178100:ℝ)/100000 ≤ exp eulerMascheroniConstant ∧
    exp eulerMascheroniConstant ≤ 178114/100000 := by
  constructor
  · apply le_trans _ (exp_le_exp.mpr gamma_bounds.1)
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 57718/100000) 9)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · apply le_trans (exp_le_exp.mpr gamma_bounds.2)
    apply le_trans (Real.exp_bound' (x := 57725/100000) (by norm_num) (by norm_num)
      (show 0 < 9 by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial]

theorem ln2_bounds : (726817:ℝ) ≤ 1048576 * log 2 ∧ 1048576 * log 2 ≤ 726818 := by
  constructor <;> linarith only [log_two_gt_d9, log_two_lt_d9]

end A279609Replay

namespace A279609Replay
open Real A279609Certificate

theorem log_increment {x : ℝ} (hx : 0 < x) :
    2/(2*x+1) ≤ log (1+1/x) ∧ log (1+1/x) ≤ 2*(2*x+1)/((2*x+1)^2-1) := by
  let z := 1/(2*x+1)
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z < 1 := (div_lt_one (by positivity : 0 < 2*x+1)).mpr (by linarith)
  have hid : (1+z)/(1-z) = 1+1/x := by
    apply (div_eq_iff (by linarith : 1-z ≠ 0)).mpr
    unfold z
    field_simp
    ring
  have hl := sum_range_le_log_div hz hz' 1
  have hu := log_div_le_sum_range_add hz hz' 0
  rw [hid] at hl hu
  norm_num at hl hu
  have he : (2:ℝ)/(2*x+1) = 2*z := by unfold z; ring
  have hd : 0 < (2*x+1)^2-1 := by nlinarith
  have hz2 : 0 < 1-z^2 := by nlinarith
  have he' : 2*(2*x+1)/((2*x+1)^2-1) = 2*(z/(1-z^2)) := by
    rw [← mul_div_assoc]
    apply (div_eq_div_iff hd.ne' hz2.ne').mpr
    unfold z
    field_simp
  rw [he, he', one_div x]
  constructor <;> linarith

private noncomputable def corrected (n : ℕ) : ℝ :=
  (harmonic n:ℝ) - log n - 1 / (2*((n:ℝ)+1))

private theorem corr_step (n : ℕ) (hn : 0 < n) : corrected (n+1) ≤ corrected n := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have hr : log (1+1/(n:ℝ)) = log ((n:ℝ)+1) - log n := by
    rw [← log_div (by positivity) h.ne', add_div, div_self h.ne']
  have hl := (log_increment h).1
  rw [hr] at hl
  have hd : 1 / ((n:ℝ)+1) + 1/(2*((n:ℝ)+1)) - 1/(2*((n:ℝ)+1+1)) ≤ 2/(2*(n:ℝ)+1) := by
    field_simp
    nlinarith
  unfold corrected
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add_one,
    ← one_div]
  linarith only [hl,hd]

theorem offset_sharp {n : ℕ} (hn : 3 ≤ n) :
    eulerMascheroniConstant + 1/(4*(n:ℝ)) ≤ (harmonic n:ℝ) - log n := by
  have ht : ∀ m : ℕ, n ≤ m → corrected m ≤ corrected n := by
    intro m h
    induction m, h using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (corr_step m (by omega)).trans ih
  have hs := ht (4*n) (by omega)
  have hu := (offset_bounds (show 0 < 4*n by omega)).1
  have hr : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hineq : 1/(4*(n:ℝ)) + 1/(2*(4*(n:ℝ)+1)) ≤ 1/(2*((n:ℝ)+1)) := by
    field_simp
    nlinarith
  unfold corrected at hs
  push_cast at hs hu
  linarith only [hs,hu,hineq]

end A279609Replay

namespace A279609Replay
open Real A279609Certificate
open ArithmeticFunction (sigma sigma_one_apply_prime_pow isMultiplicative_sigma)

theorem log_power_lower {x b k : ℕ} (h : (1 <<< b) ≤ x ^ k) :
    (b:ℝ) * log 2 ≤ (k:ℝ) * log x := by
  rw [Nat.one_shiftLeft] at h
  have h' : (2:ℝ)^b ≤ (x:ℝ)^k := by exact_mod_cast h
  simpa only [log_pow] using log_le_log (by positivity) h'

theorem log_power_upper {x b k : ℕ} (hx : 0 < x) (h : x ^ k ≤ (1 <<< b)) :
    (k:ℝ) * log x ≤ (b:ℝ) * log 2 := by
  rw [Nat.one_shiftLeft] at h
  have h' : (x:ℝ)^k ≤ (2:ℝ)^b := by exact_mod_cast h
  simpa only [log_pow] using log_le_log (by positivity) h'

noncomputable def level (p m : ℕ) := log (1+1/(m:ℝ)) / log p

private theorem first_cmp {p r : ℕ} (hr : 1 < r) (h : r < p) : level p p < level r r := by
  have hr' : (1:ℝ) < r := by exact_mod_cast hr
  have h' : (r:ℝ) < p := by exact_mod_cast h
  have hr0 := zero_lt_one.trans hr'
  have hl := log_lt_log hr0 h'
  have hx := log_lt_log (by positivity : (0:ℝ)<1+1/(p:ℝ))
    (add_lt_add_right (one_div_lt_one_div_of_lt hr0 h') 1)
  exact (div_lt_div_of_pos_right hx ((log_pos hr').trans hl)).trans_le
    (div_le_div_of_nonneg_left (log_nonneg (by have := one_div_pos.mpr hr0; linarith))
      (log_pos hr') hl.le)

private theorem compare_by_logs {r p d m : ℕ} (hr : 1 < r) (hp : 1 < p)
    (hd : 0 < d) (hm : 0 < m)
    (h : (2*(m:ℝ)+1) * (2*(d:ℝ)+1) * log r < ((2*(m:ℝ)+1)^2-1) * log p) :
    level p m < level r d := by
  have hr' : 0 < log (r:ℝ) := log_pos (by exact_mod_cast hr)
  have hp' : 0 < log (p:ℝ) := log_pos (by exact_mod_cast hp)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hx : 0 < (2*(m:ℝ)+1)^2-1 := by nlinarith
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (log_increment hm').2 hp'.le)
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right (log_increment hd').1 hr'.le)
  rw [div_div, div_div]
  apply (div_lt_div_iff₀ (mul_pos hx hp') (mul_pos (by positivity) hr')).mpr
  linarith only [h]

private theorem mixed_cmp {r p d m t a b : ℕ} (hr : 1 < r) (hp : 1 < p)
    (hd : 0 < d) (hm : 0 < m) (ht : 0 < t)
    (hu : r ^ t ≤ (1 <<< b)) (hl : (1 <<< a) ≤ p ^ t)
    (h : (2*m+1)*(2*d+1)*b < ((2*m+1)^2-1)*a) : level p m < level r d := by
  have h₁ := log_power_upper (by omega) hu
  have h₂ := log_power_lower hl
  have h₃ := Nat.cast_lt (α := ℝ) |>.mpr h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by omega))] at h₃
  push_cast at h₃
  have h₄ : 0 ≤ (2*(m:ℝ)+1)^2 - 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  apply compare_by_logs hr hp hd hm
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ t)
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ (2*(m:ℝ)+1)*(2*(d:ℝ)+1)),
    mul_lt_mul_of_pos_right h₃ (log_pos (by norm_num : (1:ℝ)<2)), mul_le_mul_of_nonneg_left h₂ h₄]

theorem rateOK_spec {r d p m z : ℕ} (hr : 1 < r) (hp : 1 < p) (hd : 0 < d) (hm : 0 < m)
    (h : rateOK r d p m z = true) : level p m < level r d := by
  unfold rateOK at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl,rfl⟩,hlt⟩ := h
    exact first_cmp hr hlt
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact mixed_cmp hr hp hd hm (by positivity) h.1.1 h.1.2 h.2

theorem geom_eq {p : ℕ} (hp : p.Prime) (a : ℕ) : geom p a = sigma 1 (p^a) := by
  rw [sigma_one_apply_prime_pow hp]
  induction a with
  | zero => simp [geom]
  | succ a ih =>
    rw [geom, ih, Finset.sum_range_succ' (fun j => p^j) (a+1)]
    simp only [pow_succ', pow_zero, Finset.mul_sum]

theorem geom_pos (p a : ℕ) : 0 < geom p a := by
  cases a <;> simp [geom]

theorem val_eq {n p a : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hl : n % p^a = 0) (hu : n % p^(a+1) ≠ 0) : n.factorization p = a := by
  unfold Ne at hu
  rw [← Nat.dvd_iff_mod_eq_zero, hp.pow_dvd_iff_le_factorization hn.ne'] at hl hu
  omega

theorem sigma_update {n p a : ℕ} (hn : 0 < n) (hp : p.Prime) (ha : n.factorization p = a) :
    sigma 1 n / geom p a * (p * geom p a + 1) = sigma 1 (n*p) := by
  let v := ordCompl[p] n
  have hc : Nat.Coprime p v := Nat.coprime_ordCompl hp hn.ne'
  have hv : p^a * v = n := ha ▸ Nat.ordProj_mul_ordCompl_eq_self n p
  have hv' : p^(a+1) * v = n*p := by rw [pow_succ', mul_assoc, hv, Nat.mul_comm]
  have hs : sigma 1 n = geom p a * sigma 1 v := by
    rw [geom_eq hp, ← isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left a), hv]
  have hs' : sigma 1 (n*p) = (p * geom p a + 1) * sigma 1 v := by
    change sigma 1 (n*p) = geom p (a+1) * sigma 1 v
    rw [geom_eq hp, ← isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left (a+1)), hv']
  rw [hs, hs', Nat.mul_div_cancel_left _ (geom_pos p a), Nat.mul_comm]

end A279609Replay


namespace A279609Replay
open Real A279609Certificate
open ArithmeticFunction (sigma)

private theorem res_pos (n : ℕ) : 0 < resolution n := by
  unfold resolution
  split <;> decide

private theorem harmonic_band {n b : ℕ} (hn : 3 ≤ n)
    (h₁ : (1 <<< b) ≤ n ^ resolution n) (h₂ : n ^ resolution n ≤ (1 <<< (b+1))) :
    (hLow n b:ℝ) < 1048576 * (harmonic n:ℝ) ∧
    1048576 * (harmonic n:ℝ) ≤ (hHigh n b:ℝ) := by
  have hn' : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn'
  have he := res_pos n
  have heR : (0:ℝ) < resolution n := by exact_mod_cast he
  have hlog₁ := log_power_lower h₁
  have hlog₂ := log_power_upper hn' h₂
  have hx := div_bounds (b*726817) (resolution n) he
  have hy := div_bounds ((b+1)*726818) (resolution n) he
  have hz := div_bounds scale n hn'
  have hsmall : (b:ℝ)*726817/(resolution n:ℝ) ≤ 1048576 * log n := by
    apply (div_le_iff₀ heR).mpr
    linarith only [hlog₁, mul_le_mul_of_nonneg_left ln2_bounds.1 (Nat.cast_nonneg (α := ℝ) b)]
  have hbig : 1048576 * log n ≤ (((b+1:ℕ):ℝ)*726818)/(resolution n:ℝ) := by
    apply (le_div_iff₀ heR).mpr
    linarith only [hlog₂, mul_le_mul_of_nonneg_left ln2_bounds.2 (Nat.cast_nonneg (α := ℝ) (b+1))]
  have hx' : ((b*726817 / resolution n:ℕ):ℝ) ≤ 1048576 * log n := by
    apply hx.1.trans
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsmall
  have hy' : 1048576 * log n ≤ (((b+1)*726818 / resolution n:ℕ):ℝ)+1 := by
    apply le_trans _ hy.2
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbig
  have hz' : (1048576:ℝ) * (1/n) ≤ ((scale/n:ℕ):ℝ)+1 := by
    rw [← mul_div_assoc, mul_one]
    simpa only [scale, Nat.cast_ofNat] using hz.2
  have h₃ : eulerMascheroniConstant < (harmonic n : ℝ) - log n := by
    simpa [eulerMascheroniSeq',hn'.ne'] using eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have h₄ := (offset_bounds hn').2
  unfold hLow hHigh
  rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  constructor <;> linarith only [h₃,h₄, gamma_bounds.1, gamma_bounds.2, hx',hy',hz']

private theorem log_harmonic_band {n b j k : ℕ}
    (hb : (hLow n b:ℝ) ≤ 1048576 * (harmonic n:ℝ) ∧
      1048576 * (harmonic n:ℝ) ≤ (hHigh n b:ℝ))
    (hj : (1 <<< (20480 + j)) ≤ hLow n b ^ 1024)
    (hk : hHigh n b ^ 1024 ≤ (1 <<< (20480 + k))) :
    (j:ℝ) * 726817 ≤ 1024 * 1048576 * log (harmonic n:ℝ) ∧
    1024 * 1048576 * log (harmonic n:ℝ) ≤ (k:ℝ) * 726818 := by
  have hL : 0 < hLow n b := by
    unfold hLow
    exact (by decide : 0 < 605217).trans_le (Nat.le_add_left _ _)
  have hU : 0 < hHigh n b := by
    unfold hHigh
    apply lt_of_lt_of_le _ (Nat.le_add_right _ _)
    exact (by decide : 0 < 605293).trans_le (Nat.le_add_left _ _)
  have hLp : (0:ℝ) < hLow n b := by exact_mod_cast hL
  have hH : 0 < (harmonic n:ℝ) := by linarith only [hb.1,hLp]
  have hl := log_le_log hLp hb.1
  have hu := log_le_log (hLp.trans_le hb.1) hb.2
  have hid : log (1048576 * (harmonic n:ℝ)) = 20 * log 2 + log (harmonic n:ℝ) := by
    rw [log_mul (by norm_num) hH.ne', show (1048576:ℝ) = 2^20 by norm_num, log_pow]
    norm_num
  rw [hid] at hl hu
  have h₁ := log_power_lower hj
  have h₂ := log_power_upper hU hk
  push_cast at h₁ h₂
  constructor
  · linarith only [h₁,hl,mul_le_mul_of_nonneg_left ln2_bounds.1 (Nat.cast_nonneg (α := ℝ) j)]
  · linarith only [h₂,hu,mul_le_mul_of_nonneg_left ln2_bounds.2 (Nat.cast_nonneg (α := ℝ) k)]

private theorem exp_harmonic_band {n : ℕ} (hn : 3 ≤ n) :
    (4*(n:ℝ)+1)*178100 ≤ 400000 * exp (harmonic n:ℝ) ∧
    400000 * exp (harmonic n:ℝ) ≤ 4*((n:ℝ)+1)*178114 := by
  have hn' : 0 < n := by omega
  have hp : (0:ℝ) < n := by exact_mod_cast hn'
  have hl : log n + eulerMascheroniConstant + 1/(4*(n:ℝ)) ≤ (harmonic n:ℝ) := by
    linarith only [offset_sharp hn]
  have hu : (harmonic n:ℝ) ≤ log ((n:ℝ)+1) + eulerMascheroniConstant := by
    linarith only [(gamma_between_harmonics hn').1]
  constructor
  · have h := exp_le_exp.mpr hl
    rw [exp_add, exp_add, exp_log hp] at h
    have hs := Real.add_one_le_exp (1 / (4*(n:ℝ)))
    calc
      (4*(n:ℝ)+1)*178100 = 400000 * (n * (178100/100000) * (1/(4*(n:ℝ))+1)) := by
        field_simp
        ring
      _ ≤ 400000 * (n * exp eulerMascheroniConstant * exp (1 / (4*(n:ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left exp_gamma_bounds.1 hp.le) hs
          (by positivity) (by positivity)
      _ ≤ 400000 * exp (harmonic n:ℝ) := mul_le_mul_of_nonneg_left h (by norm_num)
  · have h := exp_le_exp.mpr hu
    rw [exp_add, exp_log (by positivity)] at h
    linarith only [h, mul_le_mul_of_nonneg_left exp_gamma_bounds.2
      (by positivity : (0:ℝ) ≤ (n:ℝ)+1)]

theorem gap_bounds {n b j k : ℕ} (hn : 3 ≤ n) (h : boundsOK n b j k = true) :
    (lower n b j:ℝ) < (unitGap:ℝ) * (realGap n + sigma 1 n) ∧
    (unitGap:ℝ) * (realGap n + sigma 1 n) ≤ (upper n b k:ℝ) := by
  simp only [boundsOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hb := harmonic_band hn h.1.1.1 h.1.1.2
  have hl := log_harmonic_band ⟨hb.1.le,hb.2⟩ h.1.2 h.2
  have he := exp_harmonic_band hn
  have h₁ := mul_le_mul he.1 hl.1 (by positivity) (by positivity)
  have h₂ := mul_le_mul he.2 hl.2 ((by positivity : (0:ℝ) ≤ (j:ℝ)*726817).trans hl.1)
    (by positivity)
  simp only [realGap, sub_add_cancel, lower, upper, unitGap, scale, weight, Nat.cast_mul,
    Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  constructor <;> linarith only [hb.1,hb.2,h₁,h₂]

end A279609Replay

namespace A279609Replay
open A279609Certificate
open ArithmeticFunction (sigma)

structure Sound (s : State) : Prop where
  size : 3 ≤ s.n
  total : s.total = sigma 1 s.n
  prime : 1 < s.prime
  denom : 0 < s.denom
  high : (unitGap:ℝ) * (realGap s.n + s.total) ≤ s.high

theorem sound_start : Sound start := by
  have hs : sigma 1 12 = 28 := by decide
  have hh := (gap_bounds (n := 12) (b := 229) (j := 1650) (k := 1696)
    (by decide) (by decide +kernel)).2
  rw [hs, show upper 12 229 1696 = 12770619520336384 by decide +kernel] at hh
  exact ⟨by decide, hs.symm, by decide, by decide, hh⟩

theorem step_spec (s : State) (p c : ℕ) (hs : Sound s) (hp : p.Prime)
    (h : valid s p c = true) :
    let v := advance s p c
    Sound v ∧ level v.prime v.denom < level s.prime s.denom ∧
      v.denom = p * sigma 1 (p ^ s.n.factorization p) ∧ realGap s.n < realGap v.n := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hr⟩,hg⟩,hi⟩ := h
  let v := advance s p c
  have hn : 0 < s.n := lt_of_lt_of_le (by decide) hs.size
  have hx := val_eq hn hp ha hb
  have hvn : 3 ≤ v.n := hs.size.trans (Nat.le_mul_of_pos_right s.n hp.pos)
  have hvt : v.total = sigma 1 v.n := by
    change s.total / geom p (c%32) * (p * geom p (c%32) + 1) = sigma 1 (s.n*p)
    rw [hs.total]
    exact sigma_update hn hp hx
  have hvd : 0 < v.denom := Nat.mul_pos hp.pos (geom_pos p (c%32))
  obtain ⟨hl,hu⟩ := gap_bounds hvn hg
  rw [← hvt] at hl hu
  have hv : Sound v := ⟨hvn,hvt,hp.one_lt,hvd,hu⟩
  refine ⟨hv,rateOK_spec hs.prime hp.one_lt hs.denom hvd hr,?_,?_⟩
  · change p * geom p (c%32) = _
    rw [hx, geom_eq hp]
  · have hcast := (Nat.cast_le (α := ℝ)).mpr hi
    simp only [Nat.cast_add, Nat.cast_mul] at hcast
    change (s.high:ℝ) + (unitGap:ℝ)*v.total ≤
      (lower v.n (idx c) (leftIdx c):ℝ) + (unitGap:ℝ)*s.total at hcast
    change realGap s.n < realGap v.n
    apply (mul_lt_mul_iff_right₀ (show (0:ℝ) < unitGap by exact_mod_cast (by decide : 0 < unitGap))).mp
    linarith only [hcast,hl,hs.high]

end A279609Replay

namespace A279609Replay

open A279609Certificate A279609Product A279609StepProof A279609Terminal
open ArithmeticFunction (sigma)

/-- Each successful row proves the next adjacent comparison and the strict real gap inequality before taking floors. -/
theorem verify_spec (s : State) (ps cs : List ℕ) (hs : Sound s)
    (hpr : ∀ p ∈ ps, Nat.Prime p) (h : verify s ps cs = true) :
    Adjacent s.n (level s.prime s.denom) ps ∧ GapTests s.n ps := by
  induction ps generalizing s cs with
  | nil => exact ⟨trivial,trivial⟩
  | cons p ps ih =>
    cases cs with
    | nil => simp [verify] at h
    | cons c cs =>
      rw [verify, Bool.and_eq_true] at h
      have hp := hpr p List.mem_cons_self
      obtain ⟨hnext, hrate, hden, hgap⟩ := step_spec s p c hs hp h.1
      have rest := ih (advance s p c) cs hnext (fun q hq => hpr q (List.mem_cons_of_mem _ hq)) h.2
      have heq : nextRate s.n p = level (advance s p c).prime (advance s p c).denom := by
        change rate p (s.n.factorization p) = level p (advance s p c).denom
        rw [rate_formula hp, hden]
        simp only [level, Nat.cast_mul]
      refine ⟨⟨heq.trans_lt hrate, ?_⟩, ⟨Or.inl ?_, rest.2⟩⟩
      · rw [heq]
        exact rest.1
      · unfold normalizedGap
        rw [div_div, Nat.cast_mul]
        exact div_le_div_of_nonneg_right hgap.le (by positivity)

theorem initial_rate : nextRate 6 2 = level 2 6 := by
  unfold nextRate
  rw [val_eq (a := 1) (by decide : 0 < 6) Nat.prime_two (by decide) (by decide),
    rate_formula Nat.prime_two]
  norm_num [level, show sigma 1 2 = 3 by decide]

theorem h1 : OMA.R_oeis_a279609_R1.H1 := by
  have hp : ∀ q ∈ multipliers.drop 2, Nat.Prime q :=
    fun _ hq => trace_primes (List.mem_of_mem_drop hq)
  have h := verify_spec start (multipliers.drop 2) codes sound_start hp checked
  apply A279609FirstSteps.h1_after_first_two
  · rw [initial_rate]
    exact h.1
  · exact h.2

end A279609Replay


/-!
# A279609. The converse, elementary part
We use exactly the OMA definition, including all ties among CA maximizers.
The two auxiliary inputs in this module are instantiated in Reverse.lean.
-/

namespace A279609Converse

open Real Filter Set CA279609 OMA.S_oeis_a279609
open ArithmeticFunction (sigma)

noncomputable section
def B (n : ℕ) : ℝ :=
  (harmonic n : ℝ) + exp (harmonic n : ℝ) * log (harmonic n : ℝ)

def D (n : ℕ) : ℝ := B n - (sigma 1 n : ℝ)

def BoundedBelow : Prop := ∃ L : ℝ, ∀ n : ℕ, IsCA n → L ≤ D n

def EventuallyNondecreasing : Prop :=
  ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → IsCA m → IsCA n → m < n → F m ≤ F n

def HaveMax : Prop := ∀ e : ℝ, 0 < e → ∃ m : ℕ, 1 < m ∧ Supports e m

def LagariasBound : Prop :=
  ∀ n : ℕ, 20 ≤ n → B n ≤ exp eulerMascheroniConstant * (n : ℝ) * log (log n) +
    24 * (n : ℝ) / log n

theorem ca_large (hmax : HaveMax) (N : ℕ) : ∃ m : ℕ, N < m ∧ IsCA m := by
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N+1)
  have hlog : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  let e : ℝ := (1 / ((p : ℝ) + 1) / 2) / log p
  have he : 0 < e := by unfold e; positivity
  obtain ⟨m, hm, h⟩ := hmax e he
  have hpm : p ∣ m := by
    by_contra hmiss
    have hi := missing_prime hm h hp hmiss
    unfold e at hi
    rw [div_mul_cancel₀ _ hlog.ne'] at hi
    linarith [show (0 : ℝ) < 1 / ((p : ℝ) + 1) by positivity]
  have := Nat.le_of_dvd (by omega : 0 < m) hpm
  exact ⟨m, by omega, (ca_iff m).2 ⟨hm, e, he, h⟩⟩

theorem floor_bound (n : ℕ) : (F n : ℝ) ≤ D n := by
  unfold F D B
  push_cast
  exact sub_le_sub (Int.floor_le _) le_rfl

theorem eventually_of_monotone (h : Monotonicity) : EventuallyNondecreasing :=
  ⟨0, fun m n _ hm hn hmn => h m n hm hn hmn⟩

theorem bounded_of_eventually (hmax : HaveMax) (h : EventuallyNondecreasing) :
    BoundedBelow := by
  classical
  obtain ⟨N, hN⟩ := h
  obtain ⟨m, hmN, hm⟩ := ca_large hmax N
  let T := (Finset.range (m+1)).image D
  have ht : T.Nonempty := ⟨D m, Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩⟩
  refine ⟨min (T.min' ht) (F m : ℝ), fun n hn => ?_⟩
  rcases le_or_gt n m with hnm | hmn
  · exact (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image.mpr
      ⟨n, Finset.mem_range.mpr (by omega), rfl⟩))
  · exact (min_le_right _ _).trans ((Int.cast_le.mpr
      (hN m n hmN.le hm hn hmn)).trans (floor_bound n))

/-- Neighbours are taken in the full ordered set of maximizers. -/
theorem bracket (hmax : HaveMax) {a k : ℕ} (ha : IsCA a) (hak : a ≤ k)
    (hk : ¬IsCA k) : ∃ m n : ℕ, a ≤ m ∧ m < k ∧ k < n ∧ IsCA m ∧ IsCA n ∧
      ∀ j, m < j → j < n → ¬IsCA j := by
  classical
  obtain ⟨b, hkb, hb⟩ := ca_large hmax k
  let L := (Finset.Icc a k).filter IsCA
  let R := (Finset.Icc k b).filter IsCA
  have hL : L.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hak⟩, ha⟩⟩
  have hR : R.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkb.le, le_rfl⟩, hb⟩⟩
  let m := L.max' hL
  let n := R.min' hR
  obtain ⟨hml, hm⟩ := Finset.mem_filter.mp (show m ∈ L from Finset.max'_mem L hL)
  obtain ⟨hnr, hn⟩ := Finset.mem_filter.mp (show n ∈ R from Finset.min'_mem R hR)
  obtain ⟨ham, hmk⟩ := Finset.mem_Icc.mp hml
  obtain ⟨hkn, hnb⟩ := Finset.mem_Icc.mp hnr
  refine ⟨m, n, ham, hmk.lt_of_ne (fun he => hk (he ▸ hm)),
    hkn.lt_of_ne (fun he => hk (he.symm ▸ hn)), hm, hn, ?_⟩
  intro j hmj hjn hj
  rcases le_or_gt j k with hjk | hkj
  · have hjL : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjk⟩, hj⟩
    exact (not_le_of_gt hmj) (Finset.le_max' L j hjL)
  · have hjR : j ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkj.le, by omega⟩, hj⟩
    exact (not_le_of_gt hjn) (Finset.min'_le R j hjR)

/-- Lemma 3 for a majorant concave on the positive half-line. -/
theorem interpolate_concave {q : ℝ → ℝ} (hq : ConcaveOn ℝ (Ioi 0) q)
    {a b e C s : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C) (hs : s ∈ Icc a b)
    (hl : C * exp (e*a) ≤ q a) (hr : C * exp (e*b) ≤ q b) :
    C * exp (e*s) ≤ q s := by
  have hExp : ConvexOn ℝ (Ioi 0) (fun x : ℝ => exp (e*x)) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x hx y hy u v hu hv huv
    have h := convexOn_exp.2 (mem_univ (e*x)) (mem_univ (e*y)) hu hv huv
    simpa only [smul_eq_mul, mul_add, mul_left_comm e] using h
  have hfun : ConvexOn ℝ (Ioi 0) (fun x : ℝ => C * exp (e*x) - q x) :=
    (hExp.smul hC).sub hq
  have hmax := hfun.le_max_of_mem_Icc ha hb hs
  exact sub_nonpos.mp (hmax.trans (max_le (sub_nonpos.mpr hl) (sub_nonpos.mpr hr)))

theorem transfer_concave (hmax : HaveMax) {q : ℝ → ℝ} (hq : ConcaveOn ℝ (Ioi 0) q)
    (h : ∀ᶠ n : ℕ in atTop, IsCA n → (sigma 1 n : ℝ) / n ≤ q (log n)) :
    ∀ᶠ n : ℕ in atTop, (sigma 1 n : ℝ) / n ≤ q (log n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨a,haN,ha⟩ := ca_large hmax N
  filter_upwards [eventually_ge_atTop a] with k hak
  by_cases hk : IsCA k
  · exact hN k (haN.le.trans hak) hk
  obtain ⟨m,n,ham,hmk,hkn,hm,hn,hgap⟩ := bracket hmax ha hak hk
  obtain ⟨e,_,hsm,_,heq⟩ := common_support hm hn (by omega) hgap
  have hm1 := hm.1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hmk' : log m < log k := log_lt_log hm0 (by exact_mod_cast hmk)
  have hkn' : log k < log n := log_lt_log hk0 (by exact_mod_cast hkn)
  have hml : 0 < log m := log_pos (by exact_mod_cast hm1)
  have H {j : ℕ} (hj : 0 < j) :
      exp (score e j) * exp (e*log j) = (sigma 1 j : ℝ) / j := by
    rw [← exp_add]; simp [score,height,exp_sub,exp_log,show (0:ℝ)<j by exact_mod_cast hj,
      show 0 < (sigma 1 j : ℝ) by positivity]
  have hl := hN m (by omega) hm
  have hr := hN n (by omega) hn
  rw [← H (by omega : 0 < m)] at hl
  rw [← H (by omega : 0 < n), ← heq] at hr
  refine le_trans ?_ (interpolate_concave hq hml (hml.trans (hmk'.trans hkn'))
    (exp_pos _).le ⟨hmk'.le, hkn'.le⟩ hl hr)
  rw [← H (by omega : 0 < k)]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hsm _ (by omega))) (exp_pos _).le

/-- Compose a positive concave height function with the increasing logarithm. -/
theorem concave_log_height {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    (hpos : ∀ s, 0 < s → 0 < f s) {K : ℝ} (hK : 0 ≤ K) :
    ConcaveOn ℝ (Ioi 0) (fun s => K * log (f s)) := by
  suffices h : ConcaveOn ℝ (Ioi 0) (fun s => log (f s)) from h.smul hK
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy u v hu hv huv
  have hx' := hpos x hx
  have hy' := hpos y hy
  exact (strictConcaveOn_log_Ioi.concaveOn.2 hx' hy' hu hv huv).trans
    (log_le_log (show u • f x + v • f y ∈ Ioi (0 : ℝ) from
      convex_Ioi _ hx' hy' hu hv huv) (hf.2 hx hy hu hv huv))

theorem transfer (hmax : HaveMax) {K d : ℝ} (hK : 0 ≤ K) (hd : 0 < d)
    (h : ∀ᶠ n : ℕ in atTop, IsCA n → (sigma 1 n : ℝ) / n ≤ K * log (log n + d)) :
    ∀ᶠ n : ℕ in atTop, (sigma 1 n : ℝ) / n ≤ K * log (log n + d) := by
  have hc : ConcaveOn ℝ (Ioi 0) (fun s : ℝ => s + d) :=
    (concaveOn_id (convex_Ioi _)).add_const d
  exact transfer_concave hmax (concave_log_height hc (fun _ hs => add_pos hs hd) hK) h

end
end A279609Converse

/-!
# A concave majorant for the CA endpoint errors

For large s one can sandwich K log(s+2b) between K log(s)+b/s and
K log(s)+2Kb/s. This avoids differentiating the oscillatory comparison
function in the quantitative version of the paper's argument.
-/
namespace A279609Converse

open Real Filter OMA.S_oeis_a279609
open ArithmeticFunction (sigma)

noncomputable section

theorem shift_bounds {s K b : ℝ} (hb : 0 < b) (hs : 2*b ≤ s) (hK : 1 ≤ K) :
    K * log s + b/s ≤ K * log (s + 2*b) ∧
    K * log (s + 2*b) ≤ K * log s + (K*(2*b))/s := by
  have hs' : 0 < s := by linarith
  have hx : 0 < s + 2*b := by positivity
  have hy : 0 < (s+2*b)/s := by positivity
  have hlow := one_sub_inv_le_log_of_pos hy
  have hhi := log_le_sub_one_of_pos hy
  rw [log_div hx.ne' hs'.ne', inv_div] at hlow
  rw [log_div hx.ne' hs'.ne'] at hhi
  have hstep : b/s ≤ 1 - s/(s+2*b) := by
    rw [le_sub_iff_add_le]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hs hb.le]
  have hstep' : (s+2*b)/s-1 = 2*b/s := by field_simp; ring
  rw [hstep'] at hhi
  have hpos : 0 ≤ K := by linarith
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left (hstep.trans hlow) hpos
    have h₂ := mul_le_mul_of_nonneg_right hK (show 0 ≤ b/s by positivity)
    linarith
  · rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hhi hpos]

theorem ca_bound (hB : LagariasBound) {A : ℝ} (hA : 0 ≤ A) {n : ℕ}
    (hn : 20 ≤ n) (hD : -A ≤ D n) :
    (sigma 1 n : ℝ) / n ≤ exp eulerMascheroniConstant * log (log n) + (24+A) / log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
  have hln : log n ≤ (n : ℝ) := by linarith [log_le_sub_one_of_pos hn']
  have hadd := div_le_div_of_nonneg_left hA hlog hln
  have upper := hB n hn
  unfold D at hD
  calc
    _ ≤ (exp eulerMascheroniConstant * (n : ℝ) * log (log n) +
        24 * (n : ℝ) / log n + A) / n := by
          apply div_le_div_of_nonneg_right _ hn'.le
          linarith only [hD, upper]
    _ = exp eulerMascheroniConstant * log (log n) + 24 / log n + A / n := by
          field_simp
    _ ≤ _ := by rw [add_div 24 A]; linarith

/-- A lower bound on the Lagarias difference just at CA numbers forces
a uniform asymptotic upper bound for abundancy at all integers. -/
theorem uniform_upper (hmax : HaveMax) (hB : LagariasBound) (hD : BoundedBelow) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (sigma 1 n : ℝ) / n ≤
      exp eulerMascheroniConstant * log (log n) + C / log n := by
  obtain ⟨L,hL⟩ := hD
  let b : ℝ := 24 + |L|
  let K := exp eulerMascheroniConstant
  have hb : 0 < b := by unfold b; positivity
  have hK : 1 ≤ K := by
    unfold K
    rw [← exp_zero]
    exact exp_le_exp.mpr (by linarith [one_half_lt_eulerMascheroniConstant])
  have hK' : 0 < K := exp_pos _
  have large : ∀ᶠ n : ℕ in atTop, 2*b ≤ log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2*b))
  have hca : ∀ᶠ n : ℕ in atTop, IsCA n →
      (sigma 1 n : ℝ) / n ≤ K * log (log n + 2*b) := by
    filter_upwards [large, eventually_ge_atTop (20 : ℕ)] with n hn hn' hca
    have hbound := ca_bound hB (abs_nonneg L) hn' ((neg_abs_le L).trans (hL n hca))
    exact hbound.trans (shift_bounds hb hn hK).1
  refine ⟨K*(2*b), by positivity, ?_⟩
  filter_upwards [large, transfer hmax hK'.le (by positivity : 0 < 2*b) hca] with n hn h
  exact h.trans (shift_bounds hb hn hK).2

end
end A279609Converse

namespace A279609Port

open Real Filter CA279609 OMA.S_oeis_a279609 A279609Converse
open ArithmeticFunction (sigma)

-- Adapted from Robin1984, ColossallyAbundant/CAProfile.lean (Apache-2.0).
/-- The abundancy ratio is bounded by the harmonic sum over `1, ..., n`:
`sigma(n) / n = sum_{d|n} 1/d <= H_n`. -/
theorem abundancy_le_harmonic {n : Nat} (hn : 0 < n) :
    (ArithmeticFunction.sigma 1 n : ℝ) / n ≤ (harmonic n : Real) := by
  rw [ArithmeticFunction.sigma_eq_sum_div]
  have hnR : (0 : Real) < (n : Real) := by exact_mod_cast hn
  calc
    ((∑ d ∈ n.divisors, (n / d) ^ 1 : Nat) : Real) / (n : Real)
        = (∑ d ∈ n.divisors, ((n / d : Nat) : Real)) / (n : Real) := by
      simp
    _ = ∑ d ∈ n.divisors, (((n / d : Nat) : Real) / (n : Real)) := by
      rw [Finset.sum_div]
    _ = ∑ d ∈ n.divisors, ((d : Real)⁻¹) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdR : (d : Real) ≠ 0 := by exact_mod_cast (ne_of_gt hdpos)
      have hmulNat : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hmulReal :
          (d : Real) * ((n / d : Nat) : Real) = (n : Real) := by
        exact_mod_cast hmulNat
      field_simp [hdR, ne_of_gt hnR]
      nlinarith
    _ ≤ ∑ d ∈ Finset.Icc 1 n, ((d : Real)⁻¹) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact Finset.mem_Icc.mpr
          ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
      · intro d _hdIcc _hdNot
        exact inv_nonneg.mpr (by positivity)
    _ = (harmonic n : Real) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
        Rat.cast_natCast]

/-- A positive exponent forces the objective to tend to zero. -/
theorem maximizers : HaveMax := by
  intro e he
  let g (k : ℕ) : ℝ := (sigma 1 k : ℝ) / (k : ℝ) ^ (1+e)
  have h2 : 0 < g 2 := by unfold g; positivity
  have hp : Tendsto (fun n : ℕ => (n : ℝ)^(-e)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log n / (n : ℝ)^e) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop he).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((hp.add hl).eventually (gt_mem_nhds (show (0:ℝ)+0 < g 2 by simpa using h2)))
  let S := Finset.Icc 2 (N+2)
  have hmem : 2 ∈ S := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  obtain ⟨m,hm,hbest⟩ := Finset.exists_max_image S g ⟨2,hmem⟩
  have hm' : 1 < m := (Finset.mem_Icc.mp hm).1
  have hobj (k : ℕ) (hk : 1 < k) : g k ≤ g m := by
    by_cases ht : k ≤ N+2
    · exact hbest k (Finset.mem_Icc.mpr ⟨hk,ht⟩)
    have hk0 : 0 < k := by omega
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    calc
      g k = ((sigma 1 k : ℝ) / k) / (k : ℝ) ^ e := by
        unfold g
        rw [Real.rpow_add hkR, Real.rpow_one, div_div]
      _ ≤ (1+log k) / (k : ℝ) ^ e :=
        div_le_div_of_nonneg_right
          ((abundancy_le_harmonic hk0).trans (harmonic_le_one_add_log k)) (by positivity)
      _ = (k : ℝ)^(-e) + log k / (k : ℝ)^e := by
        rw [add_div, one_div, Real.rpow_neg hkR.le]
      _ ≤ g 2 := le_of_lt (hN k (by omega))
      _ ≤ g m := hbest 2 hmem
  have hlog {j : ℕ} (hj : 1 < j) :
      log ((sigma 1 j : ℝ) / (j : ℝ) ^ (1+e)) = score e j := by
    have h : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    rw [log_div (by positivity) (by positivity), log_rpow h]
    unfold score height
    ring
  refine ⟨m,hm',fun k hk => ?_⟩
  rw [← hlog hk, ← hlog hm']
  have hk0 : 0 < k := by omega
  exact log_le_log (by positivity) (hobj k hk)

/-- The three analytic estimates are explicit arguments. -/
theorem criteriaFromEstimates
    (upper : ∀ (_ : RiemannHypothesis) (n : ℕ), 5041 ≤ n →
      (sigma 1 n : ℝ) ≤ exp eulerMascheroniConstant * (n : ℝ) * log (log n))
    (hB : ∀ n : ℕ, 20 ≤ n → B n ≤ exp eulerMascheroniConstant * (n : ℝ) * log (log n) +
      7 * (n : ℝ) / log n)
    (osc : ¬ RiemannHypothesis →
      ∃ β C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < C ∧
        ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 3 ≤ n ∧
          exp eulerMascheroniConstant * (n : ℝ) * log (log n) +
            C * (n : ℝ) * log (log n) / Real.rpow (log n) β ≤ (sigma 1 n : ℝ)) :
    (RiemannHypothesis ↔ Monotonicity) ∧
    (RiemannHypothesis ↔ EventuallyNondecreasing) ∧
    (RiemannHypothesis ↔ BoundedBelow) := by
  have forward (h : RiemannHypothesis) : Monotonicity := by
    refine OMA.R_oeis_a279609_R1.main A279609Replay.h1 CA279609.supportBound ?_
      A279609.smoothBound
    intro n hn
    have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    apply (div_le_iff₀ hpos).mpr
    rw [mul_right_comm]
    exact upper h n hn
  have lagarias : LagariasBound := by
    intro n hn
    have hl : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
    apply (hB n hn).trans
    gcongr
    norm_num
  have back (hD : BoundedBelow) : RiemannHypothesis := by
    obtain ⟨K,hK,hU⟩ := uniform_upper maximizers lagarias hD
    by_contra hRH
    obtain ⟨β,C,hb,hhalf,hC,events⟩ := osc hRH
    have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hr : Tendsto (fun n : ℕ => (log n)^(1-β)) atTop atTop :=
      (tendsto_rpow_atTop (show 0 < 1-β by linarith)).comp ht
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (hU.and (((Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1 : ℝ))).and
        (hr.eventually (eventually_gt_atTop (K/C)))))
    obtain ⟨n,hn,hn3,hbad⟩ := events N
    obtain ⟨hu,hh,hx⟩ := hN n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hl : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
    change 1 ≤ log (log n) at hh
    change K / C < (log n)^(1-β) at hx
    rw [Real.rpow_sub hl, Real.rpow_one] at hx
    have hsmall : K / log n < C / (log n)^β := by
      field_simp at hx ⊢
      linarith
    have hgap : K / log n < C * log (log n) / (log n)^β := by
      apply hsmall.trans_le
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hC.le hh) (by positivity)
    have hlarge := (div_le_iff₀ hn0).mp hu
    have hf := mul_lt_mul_of_pos_right hgap hn0
    change _ + C * (n : ℝ) * log (log n) / (log n)^β ≤ _ at hbad
    apply (not_lt_of_ge (hbad.trans hlarge))
    calc
      _ = exp eulerMascheroniConstant * (n : ℝ) * log (log n) + K / log n * n := by ring
      _ < exp eulerMascheroniConstant * (n : ℝ) * log (log n) +
        C * log (log n) / (log n)^β * n := by linarith only [hf]
      _ = _ := by ring
  have ev := fun h => eventually_of_monotone (forward h)
  have bd := bounded_of_eventually maximizers
  exact ⟨⟨forward,fun h => back (bd (eventually_of_monotone h))⟩,
    ⟨ev,fun h => back (bd h)⟩,⟨fun h => bd (ev h),back⟩⟩

end A279609Port

theorem solution :
    let isCA : ℕ → Prop := fun n =>
      1 < n ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 < k →
        (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤
          (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ (1 + ε)
    let gap : ℕ → ℝ := fun n =>
      (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) -
        (ArithmeticFunction.sigma 1 n : ℝ)
    (RiemannHypothesis ↔
      ∀ m n : ℕ, isCA m → isCA n → m < n → ⌊gap m⌋ ≤ ⌊gap n⌋) ∧
    (RiemannHypothesis ↔
      ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → isCA m → isCA n → m < n → ⌊gap m⌋ ≤ ⌊gap n⌋) ∧
    (RiemannHypothesis ↔ ∃ L : ℝ, ∀ n : ℕ, isCA n → L ≤ gap n) := by
  simp only [Int.floor_sub_natCast]
  exact A279609Port.criteriaFromEstimates
    LeanEval.NumberTheory.lagarias_robin_upper_bound
    LeanEval.NumberTheory.lagarias_harmonic_upper_bound
    LeanEval.NumberTheory.lagarias_robin_oscillation

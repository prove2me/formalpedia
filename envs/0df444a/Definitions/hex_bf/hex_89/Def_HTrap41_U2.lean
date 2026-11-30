-- Prove2me | Definitions.hex_bf.hex_89.Def_HTrap41_U2
-- name    : HTrap41_U2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:21:26.685779+00:00
-- url     : https://prove2.me/theorems/bf89c337-49d5-5bc2-8552-91b87795e25c
-- title:
--   Gradient-only trapping for Theorem 4.1: query-complexity bounds (part 1)
-- statement:
--   Library unit 2 of the proof of Theorem 4.1. It defines the unconstrained and cube parameter records and proves the elementary estimates behind the query-complexity bound: the number of trapping cycles and grid levels is $O(\\log(1/\\varepsilon))$, the number of quadrature subintervals per edge is at most $2+(D/2^{\\nu\\ell})^{\\kappa}$ with $\\kappa=1/(m+\\beta)$ (deterministic) or $1/(m+\\beta+1/2)$ (randomized), and the per-round query count is assembled from these.
-- source:
--   Zhou–Sugiyama–Suzuki, Finding Stationary Points under Higher-Order Smoothness: Trapping Algorithms and First-Order Lower Bounds, arXiv:2610.02791, Section 4 (Theorem 4.1, Algorithms 1–2, Lemma 4.2) and Appendix A

import Definitions.hex_20.hex_75.Def_HTrap41_U1
namespace HT
open Finset
noncomputable def parUnc (d' m : ℕ) (β L Δ ε ρ : ℝ) (rand : Bool) (x0 : E (d' + 1)) : Par :=
  ⟨d', m, β, L, ε, ρ, false, rand, fun i => x0 i - 16 * Δ / ε / 2, 16 * Δ / ε, x0⟩
noncomputable def parCube (d' m : ℕ) (β L ε ρ : ℝ) (rand : Bool) : Par :=
  ⟨d', m, β, L, ε, ρ, true, rand, fun _ => 0, 1, 0⟩
lemma algcost_pow_between (b x : ℝ) (hb : 1 < b) (hx : 1 ≤ x) :
    ∃ n : ℕ, x ≤ b ^ n ∧ b ^ n ≤ b * x := by
  classical
  have hex : ∃ n : ℕ, x ≤ b ^ n := (pow_unbounded_of_one_lt x hb).imp fun _ h => h.le
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero]; nlinarith
  · have h1 := Nat.find_min hex (Nat.sub_lt hpos one_pos)
    have h1' : b ^ (Nat.find hex - 1) < x := lt_of_not_ge h1
    have he : Nat.find hex = (Nat.find hex - 1) + 1 := by omega
    rw [he, pow_succ]
    have : 0 < b := by linarith
    nlinarith
lemma algcost_nat_le_log (b x : ℝ) (n : ℕ) (hb : 1 < b) (hx : 0 < x) (h : b ^ n ≤ b * x) :
    (n : ℝ) ≤ 1 + Real.log x / Real.log b := by
  have hlb : 0 < Real.log b := Real.log_pos hb
  have h1 : Real.log (b ^ n) ≤ Real.log (b * x) := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (by positivity) hx.ne'] at h1
  rw [← sub_le_iff_le_add', le_div_iff₀ hlb]
  have : ((n:ℝ) - 1) * Real.log b = n * Real.log b - Real.log b := by ring
  linarith
lemma algcost_log_bound (ε c s X : ℝ) (j : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hX0 : 0 ≤ X) (hX : X ≤ c * (1 + Real.log (1 / ε)) ^ j * (1 / ε) ^ s) :
    Real.log (1 + X) ≤ (Real.log (1 + c) + j + s) * (1 + Real.log (1 / ε)) := by
  have h1e : 1 < 1 / ε := by rw [lt_one_div (by norm_num) hε0]; simpa using hε1
  have hl0 : 0 < Real.log (1 / ε) := Real.log_pos h1e
  set l := 1 + Real.log (1 / ε) with hl
  have hl1 : 1 ≤ l := by linarith
  have hu : 1 ≤ (1 / ε) ^ s := Real.one_le_rpow h1e.le hs
  have hlj : 1 ≤ l ^ j := one_le_pow₀ hl1
  have hprod : 1 ≤ l ^ j * (1 / ε) ^ s := by nlinarith
  have h1 : 1 + X ≤ (1 + c) * (l ^ j * (1 / ε) ^ s) := by nlinarith
  have hc1 : 0 ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
  have hll : Real.log l ≤ l := by have := Real.log_le_sub_one_of_pos (by linarith : 0 < l); linarith
  calc Real.log (1 + X) ≤ Real.log ((1 + c) * (l ^ j * (1 / ε) ^ s)) :=
        Real.log_le_log (by linarith) h1
    _ = Real.log (1 + c) + (j * Real.log l + s * Real.log (1 / ε)) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_rpow (by positivity)]
    _ ≤ Real.log (1 + c) * l + (j * l + s * l) := by
        have h2 : (j:ℝ) * Real.log l ≤ j * l := mul_le_mul_of_nonneg_left hll (by positivity)
        have h3 : s * Real.log (1 / ε) ≤ s * l := mul_le_mul_of_nonneg_left (by linarith) hs
        have h4 : Real.log (1 + c) ≤ Real.log (1 + c) * l := le_mul_of_one_le_right hc1 hl1
        linarith
    _ = (Real.log (1 + c) + j + s) * l := by ring
lemma algcost_term (d' : ℕ) (ν κ D y Y : ℝ) (hν : 0 < ν) (hκ : 0 < κ) (hD : 0 ≤ D)
    (hy : 1 ≤ y) (hyY : y ≤ Y) (hY : Y ≤ 2 * (1 + D) ^ (1 / ν)) :
    y ^ d' * (2 + (D / y ^ ν) ^ κ) ≤ 2 ^ (d' + 2) * (1 + D) ^ (max ((d':ℝ) / ν) κ) := by
  set A := 1 + D with hAdef
  have hA : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  set χ := max ((d':ℝ) / ν) κ with hχ
  have hAχ1 : A ^ ((d':ℝ) / ν) ≤ A ^ χ := Real.rpow_le_rpow_of_exponent_le hA (le_max_left _ _)
  have hAχ2 : A ^ κ ≤ A ^ χ := Real.rpow_le_rpow_of_exponent_le hA (le_max_right _ _)
  have hy0 : 0 < y := by linarith
  have hAχ0 : 0 ≤ A ^ χ := by positivity
  have h1 : y ^ d' ≤ 2 ^ d' * A ^ ((d':ℝ) / ν) := by
    calc y ^ d' ≤ (2 * A ^ (1 / ν)) ^ d' := pow_le_pow_left₀ hy0.le (hyY.trans hY) d'
      _ = 2 ^ d' * A ^ ((d':ℝ) / ν) := by
        rw [mul_pow, ← Real.rpow_natCast (A ^ (1 / ν)), ← Real.rpow_mul hA0.le]
        congr 2; ring
  have hDκ : D ^ κ ≤ A ^ κ := Real.rpow_le_rpow hD (by linarith) hκ.le
  have h2 : y ^ d' * (D / y ^ ν) ^ κ ≤ 2 ^ d' * A ^ χ := by
    rw [Real.div_rpow hD (by positivity), ← Real.rpow_mul hy0.le]
    have hyp : 0 < y ^ (ν * κ) := by positivity
    rcases le_or_gt (d':ℝ) (ν * κ) with hc | hc
    · have h3 : y ^ d' ≤ y ^ (ν * κ) := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hy hc
      calc y ^ d' * (D ^ κ / y ^ (ν * κ)) ≤ D ^ κ := by
            rw [mul_div_assoc', div_le_iff₀ hyp]
            have := Real.rpow_nonneg hD κ
            nlinarith
        _ ≤ A ^ χ := hDκ.trans hAχ2
        _ ≤ 2 ^ d' * A ^ χ := le_mul_of_one_le_left hAχ0 (one_le_pow₀ (by norm_num))
    · have he : 0 ≤ (d':ℝ) - ν * κ := by linarith
      have e1 : y ^ d' * (D ^ κ / y ^ (ν * κ)) = D ^ κ * y ^ ((d':ℝ) - ν * κ) := by
        rw [Real.rpow_sub hy0, Real.rpow_natCast]; ring
      have e2 : y ^ ((d':ℝ) - ν * κ) ≤ 2 ^ ((d':ℝ) - ν * κ) * A ^ (((d':ℝ) - ν * κ) / ν) := by
        calc y ^ ((d':ℝ) - ν * κ) ≤ (2 * A ^ (1 / ν)) ^ ((d':ℝ) - ν * κ) :=
              Real.rpow_le_rpow hy0.le (hyY.trans hY) he
          _ = _ := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hA0.le]
              congr 2; ring
      have e3 : (2:ℝ) ^ ((d':ℝ) - ν * κ) ≤ 2 ^ d' := by
        rw [← Real.rpow_natCast (2:ℝ) d']
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [mul_pos hν hκ])
      have e4 : A ^ κ * A ^ (((d':ℝ) - ν * κ) / ν) = A ^ ((d':ℝ) / ν) := by
        rw [← Real.rpow_add hA0]; congr 1; field_simp; ring
      rw [e1]
      calc D ^ κ * y ^ ((d':ℝ) - ν * κ) ≤ A ^ κ * (2 ^ d' * A ^ (((d':ℝ) - ν * κ) / ν)) :=
            mul_le_mul hDκ (e2.trans (mul_le_mul_of_nonneg_right e3 (by positivity)))
              (by positivity) (by positivity)
        _ = 2 ^ d' * A ^ ((d':ℝ) / ν) := by rw [← e4]; ring
        _ ≤ 2 ^ d' * A ^ χ := mul_le_mul_of_nonneg_left hAχ1 (by positivity)
  have h4 : y ^ d' ≤ 2 ^ d' * A ^ χ := h1.trans (mul_le_mul_of_nonneg_left hAχ1 (by positivity))
  have h5 : (0:ℝ) ≤ 2 ^ d' * A ^ χ := by positivity
  calc y ^ d' * (2 + (D / y ^ ν) ^ κ) = 2 * y ^ d' + y ^ d' * (D / y ^ ν) ^ κ := by ring
    _ ≤ 2 * (2 ^ d' * A ^ χ) + 2 ^ d' * A ^ χ := by linarith
    _ ≤ 2 ^ (d' + 2) * A ^ χ := by rw [pow_add]; nlinarith
lemma algcost_sum (d' J : ℕ) (ν κ D : ℝ) (hν : 0 < ν) (hκ : 0 < κ) (hD : 0 ≤ D)
    (hJ : (2:ℝ) ^ J ≤ 2 * (1 + D) ^ (1 / ν)) :
    ∑ ℓ ∈ range (J + 1), ((2:ℝ) ^ ℓ) ^ d' * (2 + (D / ((2:ℝ) ^ ℓ) ^ ν) ^ κ) ≤
      ((J:ℝ) + 1) * (2 ^ (d' + 2) * (1 + D) ^ (max ((d':ℝ) / ν) κ)) := by
  have : ∀ ℓ ∈ range (J + 1), ((2:ℝ) ^ ℓ) ^ d' * (2 + (D / ((2:ℝ) ^ ℓ) ^ ν) ^ κ) ≤
      2 ^ (d' + 2) * (1 + D) ^ (max ((d':ℝ) / ν) κ) := by
    intro ℓ hℓ
    rw [mem_range] at hℓ
    exact algcost_term d' ν κ D _ _ hν hκ hD (one_le_pow₀ (by norm_num))
      (pow_le_pow_right₀ (by norm_num) (by omega)) hJ
  calc _ ≤ ∑ ℓ ∈ range (J + 1), (2:ℝ) ^ (d' + 2) * (1 + D) ^ (max ((d':ℝ) / ν) κ) := sum_le_sum this
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
lemma algcost_witness (A a : ℝ) (n : ℕ) (ha : 0 < a) (hA : 0 ≤ A) (hn : A ^ (1 / a) ≤ n) :
    A * (1 / (n:ℝ)) ^ a ≤ 1 := by
  rcases hA.eq_or_lt with h | h
  · rw [← h]; simp
  · have hz : 0 < A ^ (1 / a) := Real.rpow_pos_of_pos h _
    have hn0 : (0:ℝ) < n := hz.trans_le hn
    have h2 : A ≤ (n:ℝ) ^ a := by
      calc A = (A ^ (1 / a)) ^ a := by
              rw [← Real.rpow_mul hA, one_div_mul_cancel ha.ne', Real.rpow_one]
        _ ≤ (n:ℝ) ^ a := Real.rpow_le_rpow hz.le hn ha.le
    rw [Real.div_rpow zero_le_one hn0.le, Real.one_rpow, mul_one_div, div_le_one (by positivity)]
    exact h2
lemma algcost_lagC_nonneg (m : ℕ) : 0 ≤ lagC m := by unfold lagC; positivity
lemma algcost_lagD_nonneg (m : ℕ) : 0 ≤ lagD m := by unfold lagD; positivity
lemma algcost_tE_nonneg (k m : ℕ) : 0 ≤ tE k m := by
  unfold tE; have := algcost_lagC_nonneg m; positivity
lemma algcost_rr_pos (P : Par) (hr0 : 0 < P.r0) (t : ℕ) : 0 < P.rr t := by
  unfold Par.rr; positivity
lemma algcost_rr_le (P : Par) (hr0 : 0 < P.r0) (t : ℕ) : P.rr t ≤ P.r0 := by
  unfold Par.rr
  exact mul_le_of_le_one_right hr0.le (pow_le_one₀ (by norm_num) (by norm_num))
lemma algcost_rr_pow_le (P : Par) (hβ : 0 < P.β) (hr0 : 0 < P.r0) (t : ℕ) :
    P.rr t ^ ((P.m:ℝ) + P.β) ≤ P.r0 ^ ((P.m:ℝ) + P.β) :=
  Real.rpow_le_rpow (algcost_rr_pos P hr0 t).le (algcost_rr_le P hr0 t) (by positivity)
lemma algcost_nu_eq (P : Par) : P.ν = ((P.m:ℝ) + P.β) + 1 := by unfold Par.ν; ring
lemma algcost_K0_le (P : Par) (hβ : 0 < P.β) (hL : 0 ≤ P.L) (hε : 0 < P.ε) (hr0 : 0 < P.r0) (n : ℕ)
    (h : 8 * (P.d:ℝ) * tE P.d P.m * (P.L * P.r0 ^ ((P.m:ℝ) + P.β) / P.ε) ≤
      ((3 / 2:ℝ) ^ n) ^ ((P.m:ℝ) + P.β)) : P.K0 ≤ n := by
  classical
  set a := (P.m:ℝ) + P.β with ha
  have ha0 : 0 < a := by positivity
  have htE := algcost_tE_nonneg P.d P.m
  have hY : 0 < ((3 / 2:ℝ) ^ n) ^ a := by positivity
  have hprod : ((2 / 3:ℝ) ^ n) ^ a * ((3 / 2:ℝ) ^ n) ^ a = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← mul_pow]; norm_num
  have hc : (P.d:ℝ) * tE P.d P.m * P.L * (P.r0 * (2 / 3:ℝ) ^ n) ^ a ≤ P.ε / 8 := by
    rw [Real.mul_rpow hr0.le (by positivity)]
    have e : ((2 / 3:ℝ) ^ n) ^ a = 1 / ((3 / 2:ℝ) ^ n) ^ a := by
      rw [eq_div_iff hY.ne']; exact hprod
    rw [e]
    have h' : 8 * ((P.d:ℝ) * tE P.d P.m * P.L * P.r0 ^ a) ≤ P.ε * ((3 / 2:ℝ) ^ n) ^ a := by
      have := h; rw [show 8 * (P.d:ℝ) * tE P.d P.m * (P.L * P.r0 ^ a / P.ε) =
        8 * ((P.d:ℝ) * tE P.d P.m * P.L * P.r0 ^ a) / P.ε by ring, div_le_iff₀ hε] at this
      linarith
    rw [show (P.d:ℝ) * tE P.d P.m * P.L * (P.r0 ^ a * (1 / ((3 / 2:ℝ) ^ n) ^ a)) =
      ((P.d:ℝ) * tE P.d P.m * P.L * P.r0 ^ a) / ((3 / 2:ℝ) ^ n) ^ a by ring,
      div_le_iff₀ hY]
    linarith
  unfold Par.K0
  rw [dif_pos ⟨n, hc⟩]
  exact Nat.find_min' _ hc
lemma algcost_J_le (P : Par) (hβ : 0 < P.β) (hL : 0 ≤ P.L) (hε : 0 < P.ε) (hr0 : 0 < P.r0) (t n : ℕ)
    (h : 384 * ((P.T:ℝ) + 1) * tE P.d' (P.m + 1) * (P.L * P.r0 ^ ((P.m:ℝ) + P.β) / P.ε) ≤
      ((2:ℝ) ^ n) ^ P.ν) : P.J t ≤ n := by
  classical
  set a := (P.m:ℝ) + P.β with ha
  have htE := algcost_tE_nonneg P.d' (P.m + 1)
  have hr := algcost_rr_pos P hr0 t
  have hrr := algcost_rr_pow_le P hβ hr0 t
  have hY : 0 < ((2:ℝ) ^ n) ^ P.ν := by positivity
  set Y := ((2:ℝ) ^ n) ^ P.ν
  have hT : 0 < (P.T:ℝ) + 1 := by positivity
  have hc : tE P.d' (P.m + 1) * P.L * (P.rr t / 2 ^ n) ^ P.ν ≤ P.eps0 t / 8 := by
    rw [Real.div_rpow hr.le (by positivity), algcost_nu_eq, Real.rpow_add_one hr.ne']
    rw [← algcost_nu_eq]
    unfold Par.eps0 Par.Δs
    have h1 : 384 * ((P.T:ℝ) + 1) * tE P.d' (P.m + 1) * (P.L * P.rr t ^ a) ≤ P.ε * Y := by
      have h2 : 384 * ((P.T:ℝ) + 1) * tE P.d' (P.m + 1) * (P.L * P.rr t ^ a) ≤
          384 * ((P.T:ℝ) + 1) * tE P.d' (P.m + 1) * (P.L * P.r0 ^ a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrr hL) (by positivity)
      have h3 := h
      rw [show 384 * ((P.T:ℝ) + 1) * tE P.d' (P.m + 1) * (P.L * P.r0 ^ a / P.ε) =
        384 * ((P.T:ℝ) + 1) * tE P.d' (P.m + 1) * (P.L * P.r0 ^ a) / P.ε by ring,
        div_le_iff₀ hε] at h3
      linarith
    rw [show tE P.d' (P.m + 1) * P.L * (P.rr t ^ a * P.rr t / Y) =
        P.rr t * (tE P.d' (P.m + 1) * P.L * P.rr t ^ a) / Y by ring,
      show P.rr t * (P.ε / (4 * ((P.T:ℝ) + 1))) / 12 / 8 = P.rr t * P.ε / (384 * ((P.T:ℝ) + 1)) by
        field_simp; ring,
      div_le_div_iff₀ hY (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 hr.le
    nlinarith
  unfold Par.J
  rw [dif_pos ⟨n, hc⟩]
  exact Nat.find_min' _ hc
lemma algcost_Mg_xi (P : Par) (hβ : 0 < P.β) (hL : 0 ≤ P.L) (hε : 0 < P.ε) (hr0 : 0 < P.r0) (t ℓ : ℕ) :
    P.Mg t ℓ / P.xi t ≤ 384 * lagC (P.m + 1) ^ P.d' * Real.sqrt (P.d:ℝ) ^ P.ν * ((P.J t:ℝ) + 1) *
      ((P.T:ℝ) + 1) * (P.L * P.r0 ^ ((P.m:ℝ) + P.β) / P.ε) / ((2:ℝ) ^ ℓ) ^ P.ν := by
  set a := (P.m:ℝ) + P.β with ha
  have hr := algcost_rr_pos P hr0 t
  have hrr := algcost_rr_pow_le P hβ hr0 t
  have hlc : 0 < lagC (P.m + 1) := by unfold lagC; positivity
  have hY : 0 < ((2:ℝ) ^ ℓ) ^ P.ν := by positivity
  have hsd : 0 ≤ Real.sqrt (P.d:ℝ) ^ P.ν := by positivity
  have e : P.Mg t ℓ / P.xi t = 384 * lagC (P.m + 1) ^ P.d' * Real.sqrt (P.d:ℝ) ^ P.ν *
      ((P.J t:ℝ) + 1) * ((P.T:ℝ) + 1) * (P.L * P.rr t ^ a / P.ε) / ((2:ℝ) ^ ℓ) ^ P.ν := by
    unfold Par.Mg Par.lam Par.xi Par.tau Par.eps0 Par.Δs
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hr.le,
      algcost_nu_eq P, Real.rpow_add_one hr.ne', ← algcost_nu_eq P]
    field_simp
    ring
  rw [e]
  gcongr
noncomputable def algcost_cb (m : ℕ) : ℝ := 1 + 1 / ((m - 1).factorial : ℝ) + lagD m / (m.factorial : ℝ)
lemma algcost_qbias (m n k : ℕ) (β M : ℝ) (hβ : 0 < β) (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hkβ : 1 ≤ (k:ℝ) * β) (hM : 0 ≤ M) :
    qbias m n (n ^ k) β M ≤ algcost_cb m * M * (1 / (n:ℝ)) ^ ((m:ℝ) + β + 1 / 2) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hq0 : (0:ℝ) < 1 / n := by positivity
  have hq1 : (1:ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact hn1
  have hcb1 : 1 ≤ algcost_cb m := by
    unfold algcost_cb; have := algcost_lagD_nonneg m; have : (0:ℝ) ≤ 1 / ((m - 1).factorial : ℝ) := by positivity
    have : (0:ℝ) ≤ lagD m / (m.factorial : ℝ) := by positivity
    linarith
  have hpos : 0 ≤ (1 / (n:ℝ)) ^ ((m:ℝ) + β + 1 / 2) := by positivity
  unfold qbias
  push_cast
  split_ifs with hm
  · subst hm
    have e : 1 / ((n:ℝ) * (n:ℝ) ^ k) = (1 / (n:ℝ)) ^ (k + 1) := by
      rw [one_div_pow, pow_succ]; ring
    rw [e, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    have h1 : (1 / (n:ℝ)) ^ (((k + 1 : ℕ):ℝ) * β) ≤ (1 / (n:ℝ)) ^ (((0:ℕ):ℝ) + β + 1 / 2) := by
      apply Real.rpow_le_rpow_of_exponent_ge hq0 hq1
      push_cast; nlinarith
    calc M * (1 / (n:ℝ)) ^ (((k + 1 : ℕ):ℝ) * β) ≤ M * (1 / (n:ℝ)) ^ (((0:ℕ):ℝ) + β + 1 / 2) :=
          mul_le_mul_of_nonneg_left h1 hM
      _ ≤ _ := by
          rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hcb1
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    set c' := 1 / ((m - 1).factorial : ℝ) + lagD m / (m.factorial : ℝ) with hc'
    have hc'0 : 0 ≤ c' := by have := algcost_lagD_nonneg m; positivity
    have hcb : algcost_cb m = 1 + c' := by unfold algcost_cb; rw [hc']; ring
    set X := (1 / (n:ℝ)) ^ ((m:ℝ) - 1 + β) with hX
    have hX0 : 0 ≤ X := by positivity
    have hnk : (n:ℝ) ≤ (n:ℝ) ^ k := le_self_pow₀ hn1 (by omega)
    have e1 : (1 / (n:ℝ)) ^ ((m:ℝ) + β + 1) = X / ((n:ℝ) * n) := by
      rw [hX, show (m:ℝ) + β + 1 = ((m:ℝ) - 1 + β) + 2 by ring, Real.rpow_add hq0]
      rw [show ((2:ℝ)) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; field_simp
    have h1 : (1 / (n:ℝ)) ^ ((m:ℝ) + β + 1) ≤ (1 / (n:ℝ)) ^ ((m:ℝ) + β + 1 / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith)
    have h2 : M * X * c' / ((n:ℝ) * (n:ℝ) ^ k) ≤ c' * M * (X / ((n:ℝ) * n)) := by
      rw [show c' * M * (X / ((n:ℝ) * n)) = M * X * c' / ((n:ℝ) * n) by ring]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hnk hn0.le
    rw [← e1] at h2
    rw [hcb]
    have h3 : c' * M * (1 / (n:ℝ)) ^ ((m:ℝ) + β + 1) ≤ c' * M * (1 / (n:ℝ)) ^ ((m:ℝ) + β + 1 / 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 0 ≤ M * (1 / (n:ℝ)) ^ ((m:ℝ) + β + 1 / 2) := by positivity
    nlinarith
lemma algcost_qdev (m n : ℕ) (β M θ Λ : ℝ) (hβ : 0 < β) (hn : 1 ≤ n) (hM : 0 ≤ M) (hΛ0 : 0 ≤ Λ)
    (hΛ : Real.log (2 / θ) ≤ Λ) :
    qdev m n β M θ ≤ (1 + lagC m) / (m.factorial : ℝ) * Real.sqrt (2 * Λ) * M *
      (1 / (n:ℝ)) ^ ((m:ℝ) + β + 1 / 2) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hq0 : (0:ℝ) < 1 / n := by positivity
  have hlc := algcost_lagC_nonneg m
  unfold qdev qD
  have hs : Real.sqrt (2 * Real.log (2 / θ) / n) ≤ Real.sqrt (2 * Λ) * (1 / (n:ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  have h0 : 0 ≤ (1 + lagC m) * M * (1 / (n:ℝ)) ^ ((m:ℝ) + β) / (m.factorial : ℝ) := by positivity
  calc (1 + lagC m) * M * (1 / (n:ℝ)) ^ ((m:ℝ) + β) / (m.factorial : ℝ) *
        Real.sqrt (2 * Real.log (2 / θ) / n)
      ≤ (1 + lagC m) * M * (1 / (n:ℝ)) ^ ((m:ℝ) + β) / (m.factorial : ℝ) *
        (Real.sqrt (2 * Λ) * (1 / (n:ℝ)) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hs h0
    _ = _ := by rw [Real.rpow_add hq0 ((m:ℝ) + β) (1 / 2)]; ring
lemma algcost_nsub_det (P : Par) (hr : P.rand = false) (hβ : 0 < P.β) (t ℓ : ℕ) (hxi : 0 < P.xi t)
    (hM : 0 ≤ P.Mg t ℓ) :
    (P.nsub t ℓ : ℝ) ≤ 2 + ((1 + lagC P.m) / (P.m.factorial : ℝ) * (P.Mg t ℓ / P.xi t)) ^
      (1 / ((P.m:ℝ) + P.β)) := by
  classical
  have hlc := algcost_lagC_nonneg P.m
  set A := (1 + lagC P.m) / (P.m.factorial : ℝ) * (P.Mg t ℓ / P.xi t) with hAdef
  have hA : 0 ≤ A := by positivity
  set z := A ^ (1 / ((P.m:ℝ) + P.β)) with hz
  have hz0 : 0 ≤ z := Real.rpow_nonneg hA _
  have hok : P.nOK t ℓ (⌈z⌉₊ + 1) := by
    refine ⟨by omega, ?_⟩
    rw [if_neg (by simp [hr])]
    have hw := algcost_witness A ((P.m:ℝ) + P.β) (⌈z⌉₊ + 1) (by positivity) hA
      (by push_cast; linarith [Nat.le_ceil z])
    unfold qD
    have e : (1 + lagC P.m) * P.Mg t ℓ * (1 / ((⌈z⌉₊ + 1 : ℕ):ℝ)) ^ ((P.m:ℝ) + P.β) /
        (P.m.factorial : ℝ) = A * (1 / ((⌈z⌉₊ + 1 : ℕ):ℝ)) ^ ((P.m:ℝ) + P.β) * P.xi t := by
      rw [hAdef]; field_simp
    rw [e]
    nlinarith
  have hle : P.nsub t ℓ ≤ ⌈z⌉₊ + 1 := by
    unfold Par.nsub; rw [dif_pos ⟨_, hok⟩]; exact Nat.find_min' _ hok
  calc (P.nsub t ℓ : ℝ) ≤ ((⌈z⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hle
    _ ≤ 2 + z := by push_cast; linarith [Nat.ceil_lt_add_one hz0]
lemma algcost_nsub_rand (P : Par) (hr : P.rand = true) (hβ : 0 < P.β) (t ℓ : ℕ) (hxi : 0 < P.xi t)
    (hM : 0 ≤ P.Mg t ℓ) (Λ : ℝ) (hΛ0 : 0 ≤ Λ) (hΛ : Real.log (2 / P.theta) ≤ Λ) :
    (P.nsub t ℓ : ℝ) ≤ 2 + ((algcost_cb P.m + (1 + lagC P.m) / (P.m.factorial : ℝ) *
      Real.sqrt (2 * Λ)) * (P.Mg t ℓ / P.xi t)) ^ (1 / ((P.m:ℝ) + P.β + 1 / 2)) := by
  classical
  have hlc := algcost_lagC_nonneg P.m
  have hcb : 0 ≤ algcost_cb P.m := by unfold algcost_cb; have := algcost_lagD_nonneg P.m; positivity
  set A := (algcost_cb P.m + (1 + lagC P.m) / (P.m.factorial : ℝ) * Real.sqrt (2 * Λ)) *
    (P.Mg t ℓ / P.xi t) with hAdef
  have hA : 0 ≤ A := by positivity
  set z := A ^ (1 / ((P.m:ℝ) + P.β + 1 / 2)) with hz
  have hz0 : 0 ≤ z := Real.rpow_nonneg hA _
  have hKexp1 : 1 ≤ P.Kexp := by unfold Par.Kexp; omega
  have hKexpβ : 1 ≤ (P.Kexp:ℝ) * P.β := by
    unfold Par.Kexp; push_cast
    have h1 := Nat.le_ceil (1 / P.β)
    have h2 : 1 / P.β * P.β = 1 := one_div_mul_cancel hβ.ne'
    nlinarith
  have hok : P.nOK t ℓ (⌈z⌉₊ + 1) := by
    refine ⟨by omega, ?_⟩
    rw [if_pos hr]
    set n := ⌈z⌉₊ + 1 with hn
    have hw := algcost_witness A ((P.m:ℝ) + P.β + 1 / 2) n (by positivity) hA
      (by rw [hn]; push_cast; linarith [Nat.le_ceil z])
    have hb := algcost_qbias P.m n P.Kexp P.β (P.Mg t ℓ) hβ (by omega) hKexp1 hKexpβ hM
    have hd := algcost_qdev P.m n P.β (P.Mg t ℓ) P.theta Λ hβ (by omega) hM hΛ0 hΛ
    have e : A * (1 / (n:ℝ)) ^ ((P.m:ℝ) + P.β + 1 / 2) * P.xi t =
        algcost_cb P.m * P.Mg t ℓ * (1 / (n:ℝ)) ^ ((P.m:ℝ) + P.β + 1 / 2) +
        (1 + lagC P.m) / (P.m.factorial : ℝ) * Real.sqrt (2 * Λ) * P.Mg t ℓ *
          (1 / (n:ℝ)) ^ ((P.m:ℝ) + P.β + 1 / 2) := by
      rw [hAdef]; field_simp
    unfold Par.Kg
    nlinarith
  have hle : P.nsub t ℓ ≤ ⌈z⌉₊ + 1 := by
    unfold Par.nsub; rw [dif_pos ⟨_, hok⟩]; exact Nat.find_min' _ hok
  calc (P.nsub t ℓ : ℝ) ≤ ((⌈z⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hle
    _ ≤ 2 + z := by push_cast; linarith [Nat.ceil_lt_add_one hz0]
lemma algcost_sep_term (m d' x : ℕ) (I ns q : ℝ) (hI0 : 0 ≤ I) (hI1 : I ≤ 1) (hns0 : 0 ≤ ns)
    (hns : ns ≤ 2 + q) :
    I * (2 * ((((m:ℝ) + 1) * 2 ^ x + 1) ^ d' * (ns * ((m:ℝ) + 2)))) ≤
      2 * ((m:ℝ) + 2) ^ (d' + 1) * (((2:ℝ) ^ x) ^ d' * (2 + q)) := by
  have h2x : (1:ℝ) ≤ 2 ^ x := one_le_pow₀ (by norm_num)
  have h1 : (((m:ℝ) + 1) * 2 ^ x + 1) ^ d' ≤ ((m:ℝ) + 2) ^ d' * ((2:ℝ) ^ x) ^ d' := by
    rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity); nlinarith
  have h3 : 0 ≤ (((m:ℝ) + 1) * 2 ^ x + 1) ^ d' := by positivity
  have h4 : 0 ≤ 2 * ((((m:ℝ) + 1) * 2 ^ x + 1) ^ d' * (ns * ((m:ℝ) + 2))) := by positivity
  calc I * (2 * ((((m:ℝ) + 1) * 2 ^ x + 1) ^ d' * (ns * ((m:ℝ) + 2))))
      ≤ 1 * (2 * ((((m:ℝ) + 1) * 2 ^ x + 1) ^ d' * (ns * ((m:ℝ) + 2)))) :=
        mul_le_mul_of_nonneg_right hI1 h4
    _ ≤ 2 * ((((m:ℝ) + 2) ^ d' * ((2:ℝ) ^ x) ^ d') * ((2 + q) * ((m:ℝ) + 2))) := by
        rw [one_mul]
        gcongr
    _ = _ := by ring
lemma algcost_assemble {Ω : Type} (P : Par) (sampler : Ω → P.SIdx → ℕ → ℕ) (D κ : ℝ) (nJ : ℕ)
    (hν : 0 < P.ν) (hκ : 0 < κ) (hD : 0 ≤ D)
    (hJ : ∀ t, P.J t ≤ nJ) (h2 : (2:ℝ) ^ nJ ≤ 2 * (1 + D) ^ (1 / P.ν))
    (hn : ∀ t ℓ, (P.nsub t ℓ : ℝ) ≤ 2 + (D / ((2:ℝ) ^ ℓ) ^ P.ν) ^ κ) :
    ((P.machine sampler).toBatchAlg.numQueries : ℝ) ≤
      ((P.T:ℝ) + 1) * (2 * ((P.m:ℝ) + 2) ^ (P.d' + 1) * (((nJ:ℝ) + 1) * (2 ^ (P.d' + 2) *
        (1 + D) ^ (max ((P.d':ℝ) / P.ν) κ))) + ((P.m:ℝ) + 1) ^ P.d) := by
  set B := 2 * ((P.m:ℝ) + 2) ^ (P.d' + 1) * (((nJ:ℝ) + 1) * (2 ^ (P.d' + 2) *
        (1 + D) ^ (max ((P.d':ℝ) / P.ν) κ))) + ((P.m:ℝ) + 1) ^ P.d with hB
  have hcard : ∀ t, ((Fintype.card (P.QI t) : ℕ) : ℝ) ≤ B := by
    intro t
    simp only [Par.QI, Fintype.card_sum, Par.SepI, Par.TermI, Fintype.card_sigma,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, prod_const, card_univ]
    push_cast
    rw [hB]
    apply add_le_add
    · calc ∑ x : Fin (P.J t + 1), (if t < P.T then (1:ℝ) else 0) * (2 * ((((P.m:ℝ) + 1) * 2 ^ (x:ℕ) + 1) ^ P.d' *
            ((P.nsub t x : ℝ) * ((P.m:ℝ) + 2))))
          ≤ ∑ x : Fin (P.J t + 1), 2 * ((P.m:ℝ) + 2) ^ (P.d' + 1) * (((2:ℝ) ^ (x:ℕ)) ^ P.d' *
            (2 + (D / ((2:ℝ) ^ (x:ℕ)) ^ P.ν) ^ κ)) := by
            apply sum_le_sum; intro x _
            apply algcost_sep_term
            · split_ifs <;> norm_num
            · split_ifs <;> norm_num
            · positivity
            · exact hn t x
        _ = 2 * ((P.m:ℝ) + 2) ^ (P.d' + 1) * ∑ ℓ ∈ range (P.J t + 1), ((2:ℝ) ^ ℓ) ^ P.d' *
            (2 + (D / ((2:ℝ) ^ ℓ) ^ P.ν) ^ κ) := by
            rw [← mul_sum, Fin.sum_univ_eq_sum_range
              (fun ℓ => ((2:ℝ) ^ ℓ) ^ P.d' * (2 + (D / ((2:ℝ) ^ ℓ) ^ P.ν) ^ κ))]
        _ ≤ 2 * ((P.m:ℝ) + 2) ^ (P.d' + 1) * (((P.J t:ℝ) + 1) * (2 ^ (P.d' + 2) *
            (1 + D) ^ (max ((P.d':ℝ) / P.ν) κ))) := by
            gcongr
            exact algcost_sum _ _ _ _ _ hν hκ hD ((pow_le_pow_right₀ (by norm_num) (hJ t)).trans h2)
        _ ≤ _ := by
            gcongr
            exact_mod_cast hJ t
    · split_ifs <;> simp <;> positivity
  rw [Machine.numQueries_eq]
  calc _ = ∑ t ∈ range (P.T + 1), ((Fintype.card (P.QI t) : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ t ∈ range (P.T + 1), B := sum_le_sum fun t _ => hcard t
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
end HT



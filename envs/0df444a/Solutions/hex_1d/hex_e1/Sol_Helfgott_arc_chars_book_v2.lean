-- Prove2me | solution 1 for Helfgott.arc_chars_book_v2
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-11T08:46:07.796918+00:00
-- url     : https://prove2.me/submissions/6ad471a9-32c3-4be1-be65-8e76e9ac6dc4

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_8d.hex_40.Def_Helfgott_EtaPlusL2_v4
import Definitions.hex_a7.hex_df.Def_Helfgott_MajorArcsBook
import Definitions.hex_71.hex_3f.Def_Helfgott_coprimePart
import Definitions.hex_e4.hex_43.Def_Helfgott_cP_book
import Definitions.hex_1f.hex_34.Def_Helfgott_ScharReal
import Theorems.hex_d4.hex_59.Thm_Helfgott_norm_S_sub_coprime_le_book
import Theorems.hex_a7.hex_65.Thm_Helfgott_thm_7_1_4_one_book
import Theorems.hex_2f.hex_bb.Thm_Helfgott_thm_7_1_4_odd_book
import Theorems.hex_bc.hex_9f.Thm_Helfgott_thm_7_1_4_even_book
open MeasureTheory FourierTransform Finset
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

open Helfgott (mPhi qt wrad arc Qset Bset cP ScharR)
open TernaryGoldbach.Helfgott (etaPlus S summable_etaPlus)
open TernaryGoldbach (expTsum e norm_e e_add)
open TernaryGoldbach.MajorArcs (etaPC integrable_etaPC)

theorem summable_cP {x : ℝ} (hx : 0 < x) : Summable fun n => ‖cP x n‖ := by
  simpa [cP] using summable_etaPlus hx

theorem S_etaPlus_eq_expTsum (x α : ℝ) : S etaPlus x α = expTsum (cP x) α := rfl

theorem norm_mul_e (z : ℂ) (t : ℝ) : ‖z * TernaryGoldbach.e t‖ = ‖z‖ := by
  rw [norm_mul, TernaryGoldbach.norm_e, mul_one]


theorem exp_ge_taylor {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i / i.factorial ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx n

theorem exp_nat_ge (k : ℕ) : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k

theorem exp_split_ge (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (2.7182818283 : ℝ) ^ k * ∑ i ∈ Finset.range n, u ^ i / i.factorial ≤ Real.exp (k + u) := by
  rw [Real.exp_add]
  exact mul_le_mul (exp_nat_ge k) (exp_ge_taylor hu n) (Finset.sum_nonneg fun i _ => by positivity)
    (Real.exp_pos _).le

theorem log_3e5_le : Real.log 300000 ≤ 12.62 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := exp_split_ge 12 (u := 0.62) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h ⊢; linarith

/-- `t e^{-ct}` is decreasing for `t ≥ 1/c`. -/

theorem cube_mul_exp_le' (t : ℝ) (ht : 0 ≤ t) :
    t ^ 3 * Real.exp (-t / 2) ≤ 384 * Real.exp (-t / 4) := by
  have h := Real.pow_div_factorial_le_exp (x := t / 4) (by positivity) 3
  norm_num [Nat.factorial] at h
  have e1 : Real.exp (-t / 4) = Real.exp (t / 4) * Real.exp (-t / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1]
  have := Real.exp_pos (-t / 2)
  nlinarith

theorem tsum_exp_neg_quarter_le : ∑' n : ℕ, Real.exp (-(n : ℝ) / 4) ≤ 5 := by
  have h := tsum_geometric_of_lt_one (r := Real.exp (-1 / 4)) (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by norm_num))
  have e : ∀ n : ℕ, Real.exp (-(n : ℝ) / 4) = Real.exp (-1 / 4) ^ n := fun n => by
    rw [← Real.exp_nat_mul]; ring_nf
  simp_rw [e, h]
  have : Real.exp (-1 / 4) ≤ 0.8 := by
    have := Real.add_one_le_exp (1 / 4)
    have h2 : Real.exp (-1 / 4) = (Real.exp (1 / 4))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    rw [h2, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

theorem summable_exp_neg_quarter : Summable fun n : ℕ => Real.exp (-(n : ℝ) / 4) := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul 0 (show (0:ℝ) < 1 / 4 by norm_num)
  refine h.congr fun n => ?_
  simp only [pow_zero, one_mul]; ring_nf

/-- **The terms with `(n, q) > 1`**: for `x ≥ 10⁴` and `x² ≤ 2^K`,
`Σ_{(n,q)>1} Λ(n) |η₊(n/x)| ≤ 1.94 K log q + 1`. -/

theorem sqrt_x_ge {x : ℝ} (hx : 4.9e26 ≤ x) : 2.2135e13 ≤ √x :=
  Real.le_sqrt_of_sq_le (by nlinarith)

/-- A `K` with `x² ≤ 2^K` and `1.94 K log(3·10⁵) + 1 ≤ 10⁻¹⁵ x`. -/

theorem exists_K {x : ℝ} (hx : 4.9e26 ≤ x) :
    ∃ K : ℕ, x ^ 2 ≤ 2 ^ K ∧ 1.94 * K * Real.log 300000 + 1 ≤ 1e-15 * x := by
  have hx0 : 0 < x := by linarith
  set s := √(√x) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs4 : s ^ 4 = x := by
    rw [hs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hx0.le]
  have hsge : 4.7e6 ≤ s := by
    by_contra h; push Not at h
    have : s ^ 4 < (4.7e6) ^ 4 := pow_lt_pow_left₀ h hs0 (by norm_num)
    rw [hs4] at this; norm_num at this; linarith
  have hlogx : Real.log x ≤ 4 * s := by
    rw [← hs4, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
    push_cast; linarith
  have hlog2 : 0.693 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog3 := log_3e5_le
  have hlogxnn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  set L := Real.logb 2 (x ^ 2)
  have hL : L = 2 * Real.log x / Real.log 2 := by
    simp only [L, Real.logb, Real.log_pow]; push_cast; ring
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  refine ⟨⌈L⌉₊, ?_, ?_⟩
  · have h1 : (2 : ℝ) ^ L = x ^ 2 := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    calc x ^ 2 = (2 : ℝ) ^ L := h1.symm
      _ ≤ (2 : ℝ) ^ (⌈L⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil L)
      _ = 2 ^ ⌈L⌉₊ := Real.rpow_natCast 2 _
  · have hK : (⌈L⌉₊ : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL0).le
    have hL' : L ≤ 11.55 * s := by
      rw [hL, div_le_iff₀ (by linarith)]; nlinarith
    have hK0 : (0 : ℝ) ≤ ⌈L⌉₊ := Nat.cast_nonneg _
    have hl3 : 0 ≤ Real.log 300000 := Real.log_nonneg (by norm_num)
    have h1 : 1.94 * (⌈L⌉₊ : ℝ) * Real.log 300000 ≤ 1.94 * (11.55 * s + 1) * 12.62 := by
      have := mul_le_mul (show 1.94 * (⌈L⌉₊ : ℝ) ≤ 1.94 * (11.55 * s + 1) by linarith) hlog3 hl3
        (by positivity)
      linarith
    have hs3 : (4.7e6 : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hsge 3
    have : 1e-15 * x = 1e-15 * (s * s ^ 3) := by rw [← hs4]; ring
    rw [this]
    nlinarith

theorem sum_noncoprime_etaPlus_le {x : ℝ} (hx : 1e4 ≤ x) {q K : ℕ} (hq : 1 ≤ q)
    (hK : x ^ 2 ≤ 2 ^ K) :
    ∑' n, ‖cP x n - Helfgott.coprimePart q (cP x) n‖ ≤ 1.94 * K * Real.log q + 1 := by
  have hx0 : 0 < x := by linarith
  set g : ℕ → ℝ := fun n => ‖cP x n - Helfgott.coprimePart q (cP x) n‖ with hg
  set g₁ : ℕ → ℝ := fun n => if n ∈ (q ^ K).divisors then 1.94 * Λ n else 0
  set g₂ : ℕ → ℝ := fun n => 3.15 * 384 / x * Real.exp (-(n : ℝ) / 4)
  have hs₁ : Summable g₁ := summable_of_ne_finset_zero (s := (q ^ K).divisors)
    (fun n hn => by simp only [g₁, hn, ite_false])
  have hs₂ : Summable g₂ := summable_exp_neg_quarter.mul_left _
  have hpt : ∀ n, g n ≤ g₁ n + g₂ n := by
    intro n
    have hg2 : 0 ≤ g₂ n := by positivity
    have hg1 : 0 ≤ g₁ n := by
      simp only [g₁]; split_ifs
      · exact mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    by_cases hc : Nat.Coprime n q
    · have : g n = 0 := by
        simp only [hg, Helfgott.coprimePart]; rw [if_pos hc, sub_self, norm_zero]
      rw [this]; linarith
    have hgn : g n = Λ n * |etaPlus (n / x)| := by
      simp only [hg, Helfgott.coprimePart, hc, ite_false, sub_zero, cP, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [hgn]
    by_cases hΛ : Λ n = 0
    · rw [hΛ, zero_mul]; linarith
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hΛ
      · exact h
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    by_cases hny : (n : ℝ) ≤ x ^ 2
    · obtain ⟨p, k, hp, hk, rfl⟩ :=
        (isPrimePow_nat_iff _).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
      have hpq : p ∣ q := by
        by_contra h
        exact hc (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 h))
      have hkK : k ≤ K := by
        have h1 : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by norm_num)
          (by exact_mod_cast hp.two_le) k
        have h2 : (2 : ℝ) ^ k ≤ 2 ^ K := by push_cast at hny; linarith
        exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).1 h2
      have hdvd : p ^ k ∣ q ^ K := (pow_dvd_pow_of_dvd hpq k).trans (pow_dvd_pow q hkK)
      have hmem : p ^ k ∈ (q ^ K).divisors :=
        Nat.mem_divisors.2 ⟨hdvd, pow_ne_zero _ (by omega)⟩
      have : g₁ (p ^ k) = 1.94 * Λ (p ^ k) := by simp only [g₁, hmem, ite_true]
      rw [this]
      have := TernaryGoldbach.Helfgott.abs_etaPlus_le_A (t := ((p ^ k : ℕ) : ℝ) / x) (by positivity)
      nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := p ^ k)]
    · push Not at hny
      have hu : 0 ≤ (n : ℝ) / x := by positivity
      have h1 : |etaPlus (n / x)| ≤ 3.15 * ((n / x) * Real.exp (-((n : ℝ) / x) ^ 2 / 2)) := by
        have := TernaryGoldbach.MajorArcs.abs_etaPlus_le_gauss ((n : ℝ) / x)
        have hnn : 0 ≤ (n : ℝ) / x * Real.exp (-(1 / 2) * ((n : ℝ) / x) ^ 2) := by positivity
        rw [abs_of_nonneg hnn, show -(1 / 2) * ((n : ℝ) / x) ^ 2 = -((n : ℝ) / x) ^ 2 / 2
          by ring] at this
        exact this
      have hsq : (n : ℝ) ≤ ((n : ℝ) / x) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
      have h2 : Real.exp (-((n : ℝ) / x) ^ 2 / 2) ≤ Real.exp (-(n : ℝ) / 2) :=
        Real.exp_le_exp.2 (by linarith)
      have hΛn : Λ n ≤ n := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self hn0.le)
      have h3 := cube_mul_exp_le' n hn0.le
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      calc Λ n * |etaPlus (n / x)| ≤ n * (3.15 * ((n / x) * Real.exp (-(n : ℝ) / 2))) := by
            refine mul_le_mul hΛn (h1.trans ?_) (abs_nonneg _) hn0.le
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hu) (by norm_num)
        _ = 3.15 / x * ((n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / 2)) := by field_simp
        _ ≤ 3.15 / x * ((n : ℝ) ^ 3 * Real.exp (-(n : ℝ) / 2)) := by
            gcongr
            nlinarith
        _ ≤ 3.15 / x * (384 * Real.exp (-(n : ℝ) / 4)) := by gcongr
        _ = g₂ n := by simp only [g₂]; ring
        _ ≤ g₁ n + g₂ n := by linarith
  have hs : Summable g := (hs₁.add hs₂).of_nonneg_of_le (fun n => norm_nonneg _) hpt
  calc ∑' n, g n ≤ ∑' n, (g₁ n + g₂ n) := Summable.tsum_le_tsum hpt hs (hs₁.add hs₂)
    _ = ∑' n, g₁ n + ∑' n, g₂ n := hs₁.tsum_add hs₂
    _ ≤ 1.94 * K * Real.log q + 1 := by
        have e1 : ∑' n, g₁ n = 1.94 * (K * Real.log q) := by
          rw [tsum_eq_sum (s := (q ^ K).divisors) (fun n hn => by simp only [g₁, hn, ite_false])]
          rw [Finset.sum_congr rfl (g := fun n => 1.94 * Λ n) (fun n hn => by simp only [g₁, hn, ite_true]),
            ← Finset.mul_sum, ArithmeticFunction.vonMangoldt_sum]
          push_cast; rw [Real.log_pow]
        have e2 : ∑' n, g₂ n ≤ 1 := by
          simp only [g₂]
          rw [tsum_mul_left]
          have hsum := tsum_exp_neg_quarter_le
          have h0 : 0 ≤ ∑' n : ℕ, Real.exp (-(n : ℝ) / 4) := tsum_nonneg fun n => (Real.exp_pos _).le
          have : 3.15 * 384 / x ≤ 3.15 * 384 / 1e4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx
          nlinarith
        linarith

/-! ## Bombieri's identity: the principal and non-principal parts -/

theorem coprime_split {x : ℝ} (hx : 4.9e26 ≤ x) {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000) :
    ∑' n, ‖cP x n - Helfgott.coprimePart q (cP x) n‖ ≤ 1e-15 * x := by
  obtain ⟨K, hK, hD⟩ := exists_K hx
  refine (sum_noncoprime_etaPlus_le (by linarith) hq1 hK).trans ?_
  have h1 : Real.log q ≤ Real.log 300000 :=
    Real.log_le_log (by exact_mod_cast hq1) (by exact_mod_cast hq)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  nlinarith

theorem norm_expTsum_le_tsum {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) (α : ℝ) :
    ‖expTsum a α‖ ≤ ∑' n, ‖a n‖ := by
  unfold expTsum
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
  · exact ha.congr fun n => by rw [norm_mul_e]
  · congr 1; ext n; rw [norm_mul_e]

theorem expTsum_sub {a b : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖)
    (α : ℝ) : expTsum (a - b) α = expTsum a α - expTsum b α := by
  unfold expTsum
  have s1 : Summable fun n : ℕ => a n * e (n * α) :=
    Summable.of_norm (ha.congr fun n => by rw [norm_mul_e])
  have s2 : Summable fun n : ℕ => b n * e (n * α) :=
    Summable.of_norm (hb.congr fun n => by rw [norm_mul_e])
  rw [← s1.tsum_sub s2]; congr 1; ext n; simp only [Pi.sub_apply]; ring

/-- **The coprime split**: `Σ_{(n,q)>1} Λ(n)|η₊(n/x)| ≤ 10⁻¹⁵ x` for `q ≤ 3·10⁵`, `x ≥ 4.9·10²⁶`. -/

theorem norm_coprimePart_le (q : ℕ) (c : ℕ → ℂ) (n : ℕ) : ‖Helfgott.coprimePart q c n‖ ≤ ‖c n‖ := by
  unfold Helfgott.coprimePart; split_ifs <;> simp

theorem summable_sub_coprimePart {x : ℝ} (hx : 0 < x) (q : ℕ) :
    Summable fun n => ‖(cP x - Helfgott.coprimePart q (cP x)) n‖ :=
  ((summable_cP hx).add ((summable_cP hx).of_nonneg_of_le (fun _n => norm_nonneg _)
    (norm_coprimePart_le q (cP x)))).of_nonneg_of_le (fun _n => norm_nonneg _)
    fun _n => norm_sub_le _ _

/-- For `ψ` mod `q` and `aₙ` supported on `(n, q) = 1`, `S_ψ = S_{χ}` with `χ` the primitive
character inducing `ψ`. -/

theorem e_nat_mul' (b : ℕ) (t : ℝ) : e (b * t) = e t ^ b := by
  rw [e, e, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- `∑_{b < m} e(bn/m) = m` if `m ∣ n`, `0` otherwise. -/

theorem e_eq_one_iff (t : ℝ) : e t = 1 ↔ ∃ n : ℤ, t = n := by
  rw [e, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((t : ℂ) - n) * (2 * Real.pi * Complex.I) = 0 := by rw [sub_mul, ← hn]; ring
    have := (mul_eq_zero.1 this).resolve_right hpi
    exact_mod_cast sub_eq_zero.1 this
  · rintro ⟨n, rfl⟩; exact ⟨n, by push_cast; ring⟩

theorem sum_e_range (m n : ℕ) (hm : 1 ≤ m) :
    ∑ b ∈ range m, e (b * n / m) = if m ∣ n then (m : ℂ) else 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hterm : ∀ b : ℕ, e (b * n / m) = e (n / m) ^ b := fun b => by
    rw [← e_nat_mul']; congr 1; ring
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have : e ((m : ℝ) * k / m) = 1 := (e_eq_one_iff _).2 ⟨k, by push_cast; field_simp⟩
    push_cast
    simp [this]
  · have hne : e (n / m) ≠ 1 := by
      intro h
      obtain ⟨k, hk⟩ := (e_eq_one_iff _).1 h
      apply hdvd
      have : (n : ℝ) = m * k := by field_simp at hk; linarith
      have hk0 : (0 : ℤ) ≤ k := by
        by_contra hneg; push Not at hneg
        have : (k : ℝ) < 0 := by exact_mod_cast hneg
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [show (0 : ℝ) < m by positivity]
      have hz : (n : ℤ) = m * k := by exact_mod_cast this
      refine ⟨k.toNat, ?_⟩
      have : ((n : ℕ) : ℤ) = ((m * k.toNat : ℕ) : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg hk0]; exact hz
      exact_mod_cast this
    rw [geom_sum_eq hne]
    have : e (n / m) ^ m = 1 := by
      rw [← e_nat_mul', (e_eq_one_iff _).2 ⟨n, by push_cast; field_simp⟩]
    rw [this]; simp

theorem sum_moebius_divisors (g : ℕ) (_hg : 1 ≤ g) :
    ∑ d ∈ g.divisors, (μ d : ℂ) = if g = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f g)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  simp [ArithmeticFunction.intCoe_apply]

/-- **Ramanujan sum at `n` coprime to `q`**: `∑_{a < q, (a,q)=1} e(an/q) = μ(q)`. -/

theorem sum_range_mul_split {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N t : ℕ) :
    ∑ c ∈ range (N * t), g c = ∑ c₀ ∈ range N, ∑ j ∈ range t, g (c₀ + N * j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show N * (t + 1) = N * t + N by ring, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    rw [add_comm]

/-- The inner sum: `Σ_{c < Nt} f(c) e(c/Nt) = [t = 1] Σ_{c < N} f(c) e(c/N)` for `f` periodic
mod `N`. -/

theorem sum_periodic_e {N t : ℕ} (hN : 1 ≤ N) (ht : 1 ≤ t) (f : ℕ → ℂ)
    (hper : ∀ b, f (b + N) = f b) :
    ∑ c ∈ range (N * t), f c * e (c / (N * t)) =
      if t = 1 then ∑ c ∈ range N, f c * e (c / N) else 0 := by
  have hperk : ∀ b j, f (b + N * j) = f b := by
    intro b j
    induction j with
    | zero => simp
    | succ j ih => rw [show b + N * (j + 1) = (b + N * j) + N by ring, hper, ih]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  rw [sum_range_mul_split]
  have h1 : ∀ c₀ ∈ range N, ∑ j ∈ range t, f (c₀ + N * j) * e (((c₀ + N * j : ℕ) : ℝ) / (N * t)) =
      f c₀ * e (c₀ / (N * t)) * ∑ j ∈ range t, e (j * 1 / t) := by
    intro c₀ _
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hperk, mul_assoc, ← e_add]
    congr 2
    push_cast
    field_simp
  rw [sum_congr rfl h1]
  have h2 := sum_e_range t 1 ht
  simp only [Nat.cast_one] at h2
  rw [← sum_mul, h2]
  by_cases ht1 : t = 1
  · subst ht1; simp
  · rw [if_neg (by rwa [Nat.dvd_one]), if_neg ht1, mul_zero]

/-- **Gauss sum of an induced character**: for `f` periodic mod `N`, completely multiplicative,
and zero off the residues coprime to `N`,
`Σ_{b < Nr, (b, Nr) = 1} f(b) e(b/Nr) = μ(r) f(r) Σ_{c < N} f(c) e(c/N)`. -/

theorem gauss_induced {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (f : ℕ → ℂ)
    (hper : ∀ b, f (b + N) = f b) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hzero : ∀ b, ¬ Nat.Coprime b N → f b = 0) :
    ∑ b ∈ (range (N * r)).filter (fun b => Nat.Coprime b (N * r)), f b * e (b / (N * r)) =
      μ r * f r * ∑ c ∈ range N, f c * e (c / N) := by
  rw [sum_filter]
  -- `[b coprime to Nr] f(b) = Σ_{d ∣ r, d ∣ b} μ(d) f(b)`
  have h1 : ∀ b ∈ range (N * r), (if Nat.Coprime b (N * r) then f b * e (b / (N * r)) else 0) =
      ∑ d ∈ r.divisors, if d ∣ b then (μ d : ℂ) * (f b * e (b / (N * r))) else 0 := by
    intro b _
    have hg : 1 ≤ Nat.gcd r b := Nat.gcd_pos_of_pos_left _ (by omega)
    have hm := sum_moebius_divisors (Nat.gcd r b) hg
    rw [← sum_filter]
    have hfilt : r.divisors.filter (· ∣ b) = (Nat.gcd r b).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    rw [hfilt, ← sum_mul, hm]
    by_cases hbN : Nat.Coprime b N
    · by_cases hbr : Nat.gcd r b = 1
      · rw [if_pos hbr, if_pos (Nat.Coprime.mul_right hbN (Nat.coprime_comm.1 hbr)), one_mul]
      · rw [if_neg hbr, zero_mul, if_neg]
        intro h
        exact hbr (Nat.coprime_comm.1 (Nat.Coprime.coprime_mul_left_right h))
    · rw [hzero b hbN, zero_mul]; split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  -- the inner sums
  have h2 : ∀ d ∈ r.divisors, (∑ b ∈ range (N * r),
      if d ∣ b then (μ d : ℂ) * (f b * e (b / (N * r))) else 0) =
      if d = r then (μ r : ℂ) * f r * ∑ c ∈ range N, f c * e (c / N) else 0 := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨t, ht⟩, _⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
    rw [← sum_filter, ← mul_sum]
    have himg : (range (N * r)).filter (d ∣ ·) =
        (range (N * t)).map ⟨(d * ·), mul_right_injective₀ hd0.ne'⟩ := by
      ext b
      simp only [mem_filter, mem_range, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hb, ⟨c, rfl⟩⟩
        refine ⟨c, ?_, rfl⟩
        rw [ht, show N * (d * t) = d * (N * t) by ring] at hb
        exact (Nat.mul_lt_mul_left hd0).1 hb
      · rintro ⟨c, hc, rfl⟩
        refine ⟨?_, dvd_mul_right _ _⟩
        rw [ht, show N * (d * t) = d * (N * t) by ring]
        exact (Nat.mul_lt_mul_left hd0).2 hc
    rw [himg, sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have h3 : ∀ c ∈ range (N * t), f (d * c) * e (((d * c : ℕ) : ℝ) / (N * r)) =
        f d * (f c * e (c / (N * t))) := by
      intro c _
      rw [hmul, mul_assoc]
      congr 3
      rw [ht]; push_cast
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      field_simp
    rw [sum_congr rfl h3, ← mul_sum]
    have h4 := sum_periodic_e hN ht1 f hper
    rw [h4]
    by_cases htt : t = 1
    · have hdr : d = r := by rw [ht, htt, mul_one]
      subst hdr
      rw [if_pos htt, if_pos rfl]; ring
    · rw [if_neg htt, mul_zero, mul_zero, if_neg]
      intro hdr
      apply htt
      have : d * t = d * 1 := by rw [← ht, hdr, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hd0 this
  rw [sum_congr rfl h2, sum_ite_eq']
  simp [Nat.mem_divisors, show r ≠ 0 by omega]

/-! ## Primitive characters: `|τ(χ)|² = N` -/

/-- Sums over `ZMod N` as sums over `0 ≤ c < N`. -/

theorem stdAddChar_natCast_eq_e {N : ℕ} [NeZero N] (c : ℕ) :
    (ZMod.stdAddChar (c : ZMod N) : ℂ) = e (c / N) := by
  have h := ZMod.stdAddChar_coe (N := N) (c : ℤ)
  simp only [Int.cast_natCast] at h
  rw [h, e]
  congr 1
  push_cast
  ring

/-- The Gauss sum `τ(χ) = Σ_{c < N} χ(c) e(c/N)` (Mathlib's `gaussSum` with `stdAddChar`). -/

theorem sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M] (F : ZMod N → M) :
    ∑ x : ZMod N, F x = ∑ c ∈ range N, F (c : ZMod N) := by
  refine Finset.sum_nbij' (fun x : ZMod N => x.val) (fun c : ℕ => (c : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro c _; exact Finset.mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro c hc; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hc)
  · intro x _; rw [ZMod.natCast_zmod_val]

/-- `stdAddChar (c mod N) = e(c/N)`. -/

theorem norm_sq_gaussSum_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = N := by
  classical
  set ψ : AddChar (ZMod N) ℂ := ZMod.stdAddChar
  set τ := gaussSum χ ψ
  have hψ : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar N
  have hconj : ∀ x : ZMod N, (starRingEnd ℂ) (ψ x) = ψ (-x) := by
    intro x
    rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (by
      simpa [ψ, ZMod.stdAddChar_apply] using Circle.norm_coe (ZMod.toCircle x))]
  set K : ℝ := ∑ a : ZMod N, ‖χ a‖ ^ 2
  have hK : 0 < K := by
    have : ‖χ 1‖ ^ 2 ≤ K :=
      Finset.single_le_sum (f := fun a => ‖χ a‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ _)
    rw [map_one, norm_one] at this
    linarith
  -- first evaluation
  have hA1 : ∑ a : ZMod N, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = K * ‖τ‖ ^ 2 := by
    simp_rw [gaussSum_mulShift_of_isPrimitive ψ hχ, norm_mul, mul_pow, ← Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [← MulChar.star_apply', norm_star]
  -- second evaluation
  have hA2 : ∑ a : ZMod N, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = N * K := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [← Complex.mul_conj', gaussSum, map_sum, map_mul, AddChar.mulShift_apply, hconj,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ b : ZMod N, ∑ a : ZMod N, ∑ b' : ZMod N,
        χ b * ψ (a * b) * ((starRingEnd ℂ) (χ b') * ψ (-(a * b'))) =
        (N : ℂ) * (χ b * (starRingEnd ℂ) (χ b)) := by
      intro b
      rw [Finset.sum_comm]
      have h2 : ∀ b' : ZMod N, ∑ a : ZMod N,
          χ b * ψ (a * b) * ((starRingEnd ℂ) (χ b') * ψ (-(a * b'))) =
          χ b * (starRingEnd ℂ) (χ b') * ∑ a : ZMod N, ψ (a * (b - b')) := by
        intro b'
        rw [Finset.mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [show a * (b - b') = a * b + -(a * b') by ring, AddChar.map_add_eq_mul]
        ring
      simp_rw [h2, AddChar.sum_mulShift _ hψ, sub_eq_zero, ZMod.card]
      simp [Finset.sum_ite_eq]
      ring
    rw [Finset.sum_congr rfl fun b _ => this b, ← Finset.mul_sum]
    congr 1
    simp only [K]
    push_cast
    exact Finset.sum_congr rfl fun (b : ZMod N) _ => Complex.mul_conj' _
  have := hA1.symm.trans hA2
  have hK' : K ≠ 0 := hK.ne'
  field_simp at this
  linarith

theorem gaussSum_eq_sum_range {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    gaussSum χ ZMod.stdAddChar = ∑ c ∈ range N, χ (c : ZMod N) * e (c / N) := by
  rw [gaussSum, sum_zmod_eq_sum_range]
  refine sum_congr rfl fun c _ => ?_
  rw [stdAddChar_natCast_eq_e]

/-- **`|τ(χ)|² = N` for primitive `χ` mod `N`.** -/

theorem changeLevel_apply_natCast {d q : ℕ} [NeZero q] (h : d ∣ q) (χ : DirichletCharacter ℂ d)
    (b : ℕ) :
    DirichletCharacter.changeLevel h χ (b : ZMod q) = if Nat.Coprime b q then χ (b : ZMod d) else 0 := by
  split_ifs with hb
  · have := DirichletCharacter.changeLevel_eq_cast_of_dvd χ h (ZMod.unitOfCoprime b hb)
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast h] at this
    exact this
  · apply MulChar.map_nonunit
    rwa [ZMod.isUnit_iff_coprime]

/-- **`|τ(ψ)|²` for any `ψ` mod `q`**, with `c` the conductor:
`|τ(ψ)|² = c` if `q/c` is squarefree and coprime to `c`, and `0` otherwise. -/

theorem norm_sq_gaussSum {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 =
      if Squarefree (q / ψ.conductor) ∧ Nat.Coprime (q / ψ.conductor) ψ.conductor
      then (ψ.conductor : ℝ) else 0 := by
  set c := ψ.conductor with hc
  have hc0 : c ≠ 0 := DirichletCharacter.conductor_ne_zero ψ
  have : NeZero c := ⟨hc0⟩
  have hcq : c ∣ q := DirichletCharacter.conductor_dvd_level ψ
  set χ := ψ.primitiveCharacter
  have hψ : DirichletCharacter.changeLevel hcq χ = ψ := DirichletCharacter.changeLevel_primitiveCharacter ψ
  set r := q / c with hr
  have hqr : q = c * r := (Nat.mul_div_cancel' hcq).symm
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (by
    intro h0; rw [h0, mul_zero] at hqr; exact NeZero.ne q hqr)
  set f : ℕ → ℂ := fun b => χ (b : ZMod c)
  have hτ : gaussSum ψ ZMod.stdAddChar = (μ r : ℂ) * f r * gaussSum χ ZMod.stdAddChar := by
    rw [gaussSum_eq_sum_range, gaussSum_eq_sum_range]
    have h1 : ∑ b ∈ range q, ψ (b : ZMod q) * e (b / q) =
        ∑ b ∈ (range (c * r)).filter (fun b => Nat.Coprime b (c * r)), f b * e (b / (c * r)) := by
      have hqR : (c : ℝ) * r = q := by rw [hqr]; push_cast; ring
      rw [sum_filter, ← hqr, hqR]
      refine sum_congr rfl fun b _ => ?_
      rw [← hψ, changeLevel_apply_natCast]
      split_ifs <;> simp [f]
    rw [h1, gauss_induced (Nat.pos_of_ne_zero hc0) hr1 f]
    · intro b; simp [f]
    · intro a b; simp [f, map_mul]
    · intro b hb; simp only [f]
      apply MulChar.map_nonunit; rwa [ZMod.isUnit_iff_coprime]
  rw [hτ, norm_mul, norm_mul, mul_pow, mul_pow,
    norm_sq_gaussSum_of_isPrimitive (DirichletCharacter.primitiveCharacter_isPrimitive ψ)]
  have hμ : ‖(μ r : ℂ)‖ ^ 2 = if Squarefree r then 1 else 0 := by
    split_ifs with hs
    · have := ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
      rw [Complex.norm_intCast, ← Int.cast_abs, this]; norm_num
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
  have hχ : ‖f r‖ ^ 2 = if Nat.Coprime r c then 1 else 0 := by
    split_ifs with hcop
    · have := DirichletCharacter.unit_norm_eq_one χ (ZMod.unitOfCoprime r hcop)
      rw [ZMod.coe_unitOfCoprime] at this
      simp only [f, this, one_pow]
    · simp only [f]
      rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]; simp
  rw [hμ, hχ]
  split_ifs <;> simp_all

/-- The weight `w(q, c) = c [q/c squarefree and coprime to c]` (`= |τ(ψ)|²` for `ψ` mod `q` of
conductor `c`). -/

theorem dirichlet_inv_apply_unit {q : ℕ} (ψ : DirichletCharacter ℂ q) {b : ZMod q} (hb : IsUnit b) :
    ψ⁻¹ b = ψ b⁻¹ := by
  obtain ⟨u, rfl⟩ := hb
  rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]

/-- **Parseval for the characters mod `q`**: `Σ_ψ |Σ_b ψ(b) F(b)|² = φ(q) Σ_{b unit} |F(b)|²`. -/

theorem parseval_chars {q : ℕ} [NeZero q] (F : ZMod q → ℂ) :
    ∑ ψ : DirichletCharacter ℂ q, ‖∑ b, ψ b * F b‖ ^ 2 =
      q.totient * ∑ b ∈ univ.filter IsUnit, ‖F b‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have hs : ∀ (ψ : DirichletCharacter ℂ q) (b : ZMod q), (starRingEnd ℂ) (ψ b) = ψ⁻¹ b :=
    fun ψ b => MulChar.star_apply' ψ b
  simp_rw [← Complex.mul_conj', map_sum, map_mul, hs, sum_mul, mul_sum]
  -- `Σ_ψ Σ_b Σ_b' ψ(b) F(b) ψ⁻¹(b') F̄(b')`
  rw [sum_comm]
  have hinner : ∀ b : ZMod q, ∑ ψ : DirichletCharacter ℂ q, ∑ b' : ZMod q,
      ψ b * F b * (ψ⁻¹ b' * (starRingEnd ℂ) (F b')) =
      if IsUnit b then (q.totient : ℂ) * (F b * (starRingEnd ℂ) (F b)) else 0 := by
    intro b
    rw [sum_comm]
    have h1 : ∀ b' : ZMod q, ∑ ψ : DirichletCharacter ℂ q,
        ψ b * F b * (ψ⁻¹ b' * (starRingEnd ℂ) (F b')) =
        if IsUnit b' ∧ b' = b then (q.totient : ℂ) * (F b * (starRingEnd ℂ) (F b')) else 0 := by
      intro b'
      by_cases hb' : IsUnit b'
      · have h2 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb' b
        have h3 : ∑ ψ : DirichletCharacter ℂ q, ψ b * F b * (ψ⁻¹ b' * (starRingEnd ℂ) (F b')) =
            (∑ ψ : DirichletCharacter ℂ q, ψ b'⁻¹ * ψ b) * (F b * (starRingEnd ℂ) (F b')) := by
          rw [sum_mul]
          refine sum_congr rfl fun ψ _ => ?_
          rw [dirichlet_inv_apply_unit ψ hb']; ring
        rw [h3, h2]
        by_cases hbb : b' = b
        · rw [if_pos hbb, if_pos ⟨hb', hbb⟩]
        · rw [if_neg hbb, if_neg (fun h => hbb h.2), zero_mul]
      · rw [if_neg (fun h => hb' h.1)]
        refine sum_eq_zero fun ψ _ => ?_
        rw [MulChar.map_nonunit _ hb']; ring
    rw [sum_congr rfl fun b' _ => h1 b']
    by_cases hb : IsUnit b
    · rw [if_pos hb, Finset.sum_eq_single b]
      · rw [if_pos ⟨hb, rfl⟩]
      · intro b' _ hne; rw [if_neg (fun h => hne h.2)]
      · intro h; exact absurd (mem_univ b) h
    · rw [if_neg hb]
      refine sum_eq_zero fun b' _ => ?_
      rw [if_neg]; rintro ⟨hu, rfl⟩; exact hb hu
  rw [sum_congr rfl fun b _ => hinner b, ← sum_filter, ← mul_sum]

/-- `S_ψ(β) = Σ aₙ ψ(n) e(nβ)`. -/

theorem sum_char_mul_S {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q) (β : ℝ) :
    ∑ b : ZMod q, ψ b * expTsum a (b.val / q + β) =
      gaussSum ψ ZMod.stdAddChar * Helfgott.ScharR ψ⁻¹ a β := by
  have hsum : ∀ b : ZMod q, Summable fun n : ℕ => ψ b * (a n * e (n * (b.val / q + β))) := by
    intro b
    have h1 : Summable fun n : ℕ => ‖a n * e (n * (b.val / q + β))‖ := by
      refine ha.congr fun n => ?_
      rw [norm_mul_e]
    exact (Summable.of_norm h1).mul_left (ψ b)
  have e1 : ∀ b : ZMod q, ψ b * expTsum a (b.val / q + β) =
      ∑' n : ℕ, ψ b * (a n * e (n * (b.val / q + β))) := fun b => by
    rw [expTsum, tsum_mul_left]
  rw [Finset.sum_congr rfl fun b _ => e1 b, ← Summable.tsum_finsetSum fun b _ => hsum b, Helfgott.ScharR,
    ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases han : a n = 0
  · simp [han]
  have hu : IsUnit (n : ZMod q) := (ZMod.unitOfCoprime n (hcop n han)).isUnit
  have hterm : ∀ b : ZMod q, ψ b * (a n * e (n * (b.val / q + β))) =
      a n * e (n * β) * (ψ b * ZMod.stdAddChar ((n : ZMod q) * b)) := by
    intro b
    have h2 : ((n : ZMod q) * b) = ((n * b.val : ℕ) : ZMod q) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [h2, stdAddChar_natCast_eq_e, mul_add, e_add]
    push_cast
    ring_nf
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.mul_sum]
  have hg : ∑ b : ZMod q, ψ b * ZMod.stdAddChar ((n : ZMod q) * b) =
      gaussSum ψ (ZMod.stdAddChar.mulShift (hu.unit : ZMod q)) := by
    rw [gaussSum, IsUnit.unit_spec]
    rfl
  rw [hg, gaussSum_mulShift_eq ψ ZMod.stdAddChar hu.unit, IsUnit.unit_spec]
  ring

/-- `φ(q) Σ_{b unit} |S(b/q + β)|² = Σ_ψ |τ(ψ)|² |S_{ψ⁻¹}(β)|²`. -/

theorem totient_mul_sum_units {q : ℕ} [NeZero q] {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q) (β : ℝ) :
    q.totient * ∑ b ∈ (univ : Finset (ZMod q)).filter IsUnit, ‖expTsum a ((b.val : ℝ) / q + β)‖ ^ 2 =
      ∑ ψ : DirichletCharacter ℂ q, ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 * ‖Helfgott.ScharR ψ⁻¹ a β‖ ^ 2 := by
  rw [← parseval_chars]
  refine sum_congr rfl fun ψ _ => ?_
  rw [sum_char_mul_S ψ ha hcop, norm_mul, mul_pow]

/-- `(χ↑q)(b) = [(b, q) = 1] χ(b)` for `χ` mod `d ∣ q`. -/

theorem norm_Schar_le {d : ℕ} (χ : DirichletCharacter ℂ d) {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (β : ℝ) : ‖Helfgott.ScharR χ a β‖ ≤ ∑' n, ‖a n‖ := by
  have hle : ∀ n : ℕ, ‖a n * χ (n : ZMod d) * e (n * β)‖ ≤ ‖a n‖ := fun n => by
    rw [norm_mul, norm_mul, norm_e, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
  have hs : Summable fun n : ℕ => ‖a n * χ (n : ZMod d) * e (n * β)‖ :=
    ha.of_nonneg_of_le (fun n => norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum hle hs ha)

theorem summable_Schar {d : ℕ} (χ : DirichletCharacter ℂ d) {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (β : ℝ) :
    Summable fun n : ℕ => a n * χ (n : ZMod d) * e (n * β) := by
  refine Summable.of_norm (ha.of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_)
  rw [norm_mul, norm_mul, norm_e, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)

theorem Schar_sub {d : ℕ} (χ : DirichletCharacter ℂ d) {a b : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) (β : ℝ) :
    Helfgott.ScharR χ (a - b) β = Helfgott.ScharR χ a β - Helfgott.ScharR χ b β := by
  unfold Helfgott.ScharR
  rw [← (summable_Schar χ ha β).tsum_sub (summable_Schar χ hb β)]
  congr 1; ext n; simp only [Pi.sub_apply]; ring

/-- The restriction to `(n, q) = 1`. -/

theorem Schar_primitive {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (c : ℕ → ℂ) (β : ℝ) :
    Helfgott.ScharR ψ (Helfgott.coprimePart q c) β = Helfgott.ScharR ψ.primitiveCharacter (Helfgott.coprimePart q c) β := by
  unfold Helfgott.ScharR
  congr 1; ext n
  have h := changeLevel_apply_natCast (DirichletCharacter.conductor_dvd_level ψ)
    ψ.primitiveCharacter n
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at h
  rw [h]
  unfold Helfgott.coprimePart
  split_ifs <;> simp

/-- **The major-arc bound from character sums.** Let `D ≥ Σ_{(n,q) > 1} |cₙ|`. Suppose that for
every `ψ` mod `q`, the sum over the primitive character `χ` inducing `ψ⁻¹` satisfies
`|S_χ(β) - [ψ = 1] M| ≤ E`. Then for a unit `b`,
`|S(b/q + β)| ≤ D + |M|/φ(q) + √q (E + D)`. -/

theorem Schar_one_eq_expTsum {q : ℕ} [NeZero q] {a : ℕ → ℂ}
    (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q) (β : ℝ) :
    Helfgott.ScharR (1 : DirichletCharacter ℂ q) a β = expTsum a β := by
  unfold Helfgott.ScharR expTsum
  congr 1; ext n
  by_cases h : a n = 0
  · simp [h]
  · have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).2 (hcop n h)
    rw [MulChar.one_apply hu, mul_one]

theorem Schar_level_one (χ : DirichletCharacter ℂ 1) (a : ℕ → ℂ) (β : ℝ) :
    Helfgott.ScharR χ a β = expTsum a β := by
  unfold Helfgott.ScharR expTsum
  congr 1; ext n
  rw [Subsingleton.elim (n : ZMod 1) 1, map_one, mul_one]

theorem norm_gaussSum_le_sqrt_conductor {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    ‖gaussSum ψ ZMod.stdAddChar‖ ≤ √(ψ.conductor : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg (gaussSum ψ ZMod.stdAddChar)), norm_sq_gaussSum]
  split_ifs
  · exact le_rfl
  · exact Real.sqrt_le_sqrt (by positivity)

/-- **Principal and non-principal parts** of `Σ_b |S(b/q + β)|²` for `aₙ` supported on `(n, q) = 1`:
`μ²(q)/φ(q) |S(β)|² ≤ Σ_b |S(b/q + β)|² ≤ μ²(q)/φ(q) |S(β)|² + E²` when
`|τ(ψ)| |S_{ψ⁻¹}(β)| ≤ E` for all `ψ ≠ 1`. -/

theorem norm_sq_gaussSum_one {q : ℕ} [NeZero q] :
    ‖gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar‖ ^ 2 = if Squarefree q then 1 else 0 := by
  rw [norm_sq_gaussSum, DirichletCharacter.conductor_one]
  simp

theorem sum_units_sq_bounds {q : ℕ} [NeZero q] {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖)
    (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q) (β : ℝ) {E : ℝ}
    (hE : ∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 →
      ‖gaussSum ψ ZMod.stdAddChar‖ * ‖Helfgott.ScharR ψ⁻¹ a β‖ ≤ E) :
    (if Squarefree q then (1 : ℝ) else 0) / q.totient * ‖expTsum a β‖ ^ 2 ≤
        ∑ b ∈ (univ : Finset (ZMod q)).filter IsUnit, ‖expTsum a ((b.val : ℝ) / q + β)‖ ^ 2 ∧
      ∑ b ∈ (univ : Finset (ZMod q)).filter IsUnit, ‖expTsum a ((b.val : ℝ) / q + β)‖ ^ 2 ≤
        (if Squarefree q then (1 : ℝ) else 0) / q.totient * ‖expTsum a β‖ ^ 2 + E ^ 2 := by
  classical
  set F := ∑ b ∈ (univ : Finset (ZMod q)).filter IsUnit, ‖expTsum a ((b.val : ℝ) / q + β)‖ ^ 2
  have key := totient_mul_sum_units ha hcop β
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)), inv_one,
    Schar_one_eq_expTsum hcop, norm_sq_gaussSum_one] at key
  set R := ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
    ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 * ‖Helfgott.ScharR ψ⁻¹ a β‖ ^ 2
  set m : ℝ := if Squarefree q then (1 : ℝ) else 0
  have hR0 : 0 ≤ R := sum_nonneg fun _ _ => by positivity
  have hcard : (univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hR : R ≤ q.totient * E ^ 2 := by
    calc R ≤ ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, E ^ 2 := by
          refine sum_le_sum fun ψ hψ => ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (hE ψ (Finset.ne_of_mem_erase hψ)) 2
      _ = (((univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) * E ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ q.totient * E ^ 2 := by
          gcongr
          rw [← hcard]; exact_mod_cast Finset.card_erase_le
  have hF : F = (m * ‖expTsum a β‖ ^ 2 + R) / q.totient := by
    rw [eq_div_iff hφ.ne']; linarith
  rw [hF]
  constructor
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hφ.le
  · rw [div_mul_eq_mul_div, div_add' _ _ _ hφ.ne']
    exact div_le_div_of_nonneg_right (by nlinarith) hφ.le

/-! ## Numerics -/

theorem err_scaled_le {x c : ℝ} (hx : 4.9e26 ≤ x) (hc2 : 2 ≤ c) (hc3 : c ≤ 300000) :
    √c * (((7.5e-8 + 7.7e6 / √x) / √c) * x + 1e-15 * x) ≤ 4.25e-7 * x := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < √c := Real.sqrt_pos.2 (by linarith)
  have hs548 : √c ≤ 548 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hr1 : 2.2135e13 ≤ √x := sqrt_x_ge hx
  have e : √c * (((7.5e-8 + 7.7e6 / √x) / √c) * x + 1e-15 * x) =
      (7.5e-8 + 7.7e6 / √x + 1e-15 * √c) * x := by
    field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_right _ hx0.le
  have h1 : 7.7e6 / √x ≤ 7.7e6 / 2.2135e13 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr1
  have h2 : (7.5e-8 + 7.7e6 / 2.2135e13 + 1e-15 * 548 : ℝ) ≤ 4.25e-7 := by norm_num
  nlinarith

/-! ## The arcs of modulus `q` -/

/-- **[H, §10.3] for one modulus `q`** (`q̃ ≤ 3·10⁵`, `|βx| ≤ 1.2·10⁶/q̃`, `x ≥ 4.9·10²⁶`), with
`S'_q = Σ_{(n,q)=1} Λ(n) η₊(n/x) e(nα)`:
`μ²(q)/φ(q) |S'_q(β)|² ≤ Σ_b |S'_q(b/q + β)|² ≤ μ²(q)/φ(q) |S'_q(β)|² + (4.25·10⁻⁷ x)²` and
`|S'_q(β) − η̂₊(−βx) x| ≤ 2.83·10⁻⁷ x`. -/

theorem sum_Bset_eq_units {q : ℕ} [NeZero q] (F : ℝ → ℝ) (β : ℝ) :
    ∑ b ∈ Bset q, F ((b : ℝ) / q + β) =
      ∑ b ∈ (univ : Finset (ZMod q)).filter IsUnit, F ((b.val : ℝ) / q + β) := by
  rw [Finset.sum_filter, sum_zmod_eq_sum_range, Bset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcq := Finset.mem_range.1 hc
  rw [ZMod.val_cast_of_lt hcq]
  congr 1
  exact propext (ZMod.isUnit_iff_coprime c q).symm

/-! ## The arc function `F_R` and its character expansion -/

/-- `F_R(β) = Σ_{q̃ ≤ 2R, |β| < w_q} Σ_{b mod q}^* |S(b/q + β)|²`. -/

theorem solution {x : ℝ} (hx : 4.9e26 ≤ x) {q : ℕ} (hq1 : 1 ≤ q) (hqt : (qt q : ℝ) ≤ 300000)
    {β : ℝ} (hβ : |β * x| ≤ 1200000 / qt q) :
    ((if Squarefree q then (1:ℝ) else 0) / q.totient * ‖expTsum (Helfgott.coprimePart q (cP x)) β‖ ^ 2 ≤
        ∑ b ∈ Bset q, ‖expTsum (Helfgott.coprimePart q (cP x)) ((b : ℝ) / q + β)‖ ^ 2 ∧
      ∑ b ∈ Bset q, ‖expTsum (Helfgott.coprimePart q (cP x)) ((b : ℝ) / q + β)‖ ^ 2 ≤
        (if Squarefree q then (1:ℝ) else 0) / q.totient * ‖expTsum (Helfgott.coprimePart q (cP x)) β‖ ^ 2 +
          (4.25e-7 * x) ^ 2) ∧
      ‖expTsum (Helfgott.coprimePart q (cP x)) β - 𝓕 etaPC (-(β * x)) * x‖ ≤ 2.83e-7 * x := by
  have : NeZero q := ⟨by omega⟩
  have hx0 : 0 < x := by linarith
  set a := Helfgott.coprimePart q (cP x) with ha_def
  have hc := summable_cP hx0
  have ha : Summable fun n => ‖a n‖ :=
    hc.of_nonneg_of_le (fun n => norm_nonneg _) (norm_coprimePart_le q (cP x))
  have hca := summable_sub_coprimePart hx0 q
  have hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q := fun n hn => by
    by_contra h; exact hn (by simp [ha_def, Helfgott.coprimePart, h])
  have hqq : q ≤ qt q := by unfold qt; split_ifs <;> omega
  have hq3 : q ≤ 300000 := by
    have : (q : ℝ) ≤ 300000 := le_trans (by exact_mod_cast hqq) hqt
    exact_mod_cast this
  have hD := coprime_split hx hq1 hq3
  have hDa : ∑' n, ‖(cP x - a) n‖ ≤ 1e-15 * x := by
    refine le_trans (le_of_eq ?_) hD; rfl
  have hqt2 : (2 : ℝ) ≤ qt q := by
    have : 2 ≤ qt q := by unfold qt; split_ifs with h
                          · obtain ⟨k, hk⟩ := h; omega
                          · omega
    exact_mod_cast this
  have hqt0 : (0 : ℝ) < qt q := by linarith
  have hδx : β * x / x = β := by field_simp
  -- the non-principal characters
  have hE : ∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 →
      ‖gaussSum ψ ZMod.stdAddChar‖ * ‖Helfgott.ScharR ψ⁻¹ a β‖ ≤ 4.25e-7 * x := by
    intro ψ hψ
    set c' := ψ⁻¹.conductor with hc'
    have : NeZero c' := ⟨DirichletCharacter.conductor_ne_zero _⟩
    have hc'1 : c' ≠ 1 := fun h =>
      hψ (inv_eq_one.1 ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := ψ⁻¹)).2 h))
    have hc'2 : 2 ≤ c' := by have := NeZero.ne c'; omega
    have hc'q : c' ∣ q := DirichletCharacter.conductor_dvd_level _
    have hc'le : c' ≤ q := Nat.le_of_dvd (by omega) hc'q
    have hτ : ‖gaussSum ψ ZMod.stdAddChar‖ ≤ √(c' : ℝ) := by
      have := norm_gaussSum_le_sqrt_conductor ψ
      rwa [← DirichletCharacter.conductor_inv] at this
    set χ := ψ⁻¹.primitiveCharacter
    have hχ : χ.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive _
    have hS : ‖Helfgott.ScharR ψ⁻¹ a β‖ ≤ ‖Helfgott.ScharR χ (cP x) β‖ + 1e-15 * x := by
      rw [ha_def, Schar_primitive, ← ha_def]
      have h1 : Helfgott.ScharR χ a β = Helfgott.ScharR χ (cP x) β - Helfgott.ScharR χ (cP x - a) β := by
        rw [Schar_sub _ hc ha]; ring
      rw [h1]
      have h2 := norm_Schar_le χ hca β
      have := norm_sub_le (Helfgott.ScharR χ (cP x) β) (Helfgott.ScharR χ (cP x - a) β)
      linarith
    have hcr : (c' : ℝ) ≤ q := by exact_mod_cast hc'le
    have hT : ‖Helfgott.ScharR χ (cP x) β‖ ≤
        ((7.5e-8 + 7.7e6 / √x) / √(c' : ℝ)) * x := by
      rcases Nat.even_or_odd c' with hev | hod
      · have hqev : Even q := (even_iff_two_dvd.1 hev).trans hc'q |> even_iff_two_dvd.2
        have hqtq : qt q = q := by unfold qt; rw [if_pos hqev]
        have hc'3 : c' ≤ 300000 := le_trans hc'le hq3
        have hδ : |β * x| ≤ 1200000 / c' := by
          refine hβ.trans ?_
          rw [hqtq]
          exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (by omega : 0 < c')) hcr
        have := Helfgott.thm_7_1_4_even_book hx hev hc'3 χ hχ hδ
        rw [if_neg hc'1, sub_zero, hδx] at this
        exact this
      · have hc'pos : (0 : ℝ) < c' := by exact_mod_cast (by omega : 0 < c')
        have key : 2 * c' ≤ qt q := by
          unfold qt
          split_ifs with hqe
          · have h2 : 2 ∣ q := even_iff_two_dvd.1 hqe
            have hcop2 : Nat.Coprime 2 c' := (Nat.coprime_two_left).2 hod
            exact Nat.le_of_dvd (by omega) (hcop2.mul_dvd_of_dvd_of_dvd h2 hc'q)
          · omega
        have hkey : (2 * c' : ℝ) ≤ qt q := by exact_mod_cast key
        have hc'3 : c' ≤ 150000 := by
          have : (2 * c' : ℝ) ≤ 300000 := hkey.trans hqt
          have : (c' : ℝ) ≤ 150000 := by linarith
          exact_mod_cast this
        have hδ : |β * x| ≤ 600000 / c' := by
          refine hβ.trans ?_
          rw [div_le_div_iff₀ hqt0 hc'pos]; nlinarith
        have := Helfgott.thm_7_1_4_odd_book hx hod hc'3 χ hχ hδ
        rw [if_neg hc'1, sub_zero, hδx] at this
        exact this
    have hc'3r : (c' : ℝ) ≤ 300000 := hcr.trans (by exact_mod_cast hq3)
    have hc'2r : (2 : ℝ) ≤ c' := by exact_mod_cast hc'2
    calc ‖gaussSum ψ ZMod.stdAddChar‖ * ‖Helfgott.ScharR ψ⁻¹ a β‖
        ≤ √(c' : ℝ) * (((7.5e-8 + 7.7e6 / √x) / √(c' : ℝ)) * x + 1e-15 * x) :=
          mul_le_mul hτ (hS.trans (by linarith)) (norm_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ 4.25e-7 * x := err_scaled_le hx hc'2r hc'3r
  refine ⟨?_, ?_⟩
  · have hsplit := sum_units_sq_bounds ha hcop β hE
    rw [sum_Bset_eq_units (fun t => ‖expTsum a t‖ ^ 2) β]
    exact hsplit
  · -- the principal character: [H, Thm 7.1.4] for `q = 1`
    have hδ1 : |β * x| ≤ 600000 := by
      refine hβ.trans ?_
      rw [div_le_iff₀ hqt0]; nlinarith
    have h1 := Helfgott.thm_7_1_4_one_book hx (1 : DirichletCharacter ℂ 1) hδ1
    rw [hδx, Schar_level_one] at h1
    have h2 : expTsum a β = expTsum (cP x) β - expTsum (cP x - a) β := by
      rw [expTsum_sub hc ha]; ring
    have h3 := (norm_expTsum_le_tsum hca β).trans hDa
    have hsx := sqrt_x_ge hx
    have h4 : 6.24e6 / √x ≤ 6.24e6 / 2.2135e13 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx
    rw [h2]
    calc ‖expTsum (cP x) β - expTsum (cP x - a) β - 𝓕 etaPC (-(β * x)) * x‖
        ≤ ‖expTsum (cP x) β - 𝓕 etaPC (-(β * x)) * x‖ + ‖expTsum (cP x - a) β‖ := by
          have := norm_sub_le (expTsum (cP x) β - 𝓕 etaPC (-(β * x)) * x) (expTsum (cP x - a) β)
          calc _ = ‖expTsum (cP x) β - 𝓕 etaPC (-(β * x)) * x - expTsum (cP x - a) β‖ := by
                congr 1; ring
            _ ≤ _ := this
      _ ≤ (1e-18 + 6.24e6 / √x) * x + 1e-15 * x := add_le_add h1 h3
      _ ≤ 2.83e-7 * x := by nlinarith

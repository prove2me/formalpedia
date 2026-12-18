-- Prove2me | solution 1 for ShortPathDequant.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:53:20.822971+00:00
-- url     : https://prove2.me/submissions/91cf4ab7-4514-427f-8000-8506782ec768

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant
open Filter Topology

/-- Hamming-ball volume: `|B(x, r)| ≤ exp(n H(r/n))` (natural-log binary entropy) whenever
`1 ≤ r` and `r/n ≤ 1/2`. -/
private lemma ball_card_le {n : ℕ} (x : Cube n) (r : ℕ) (hn : 0 < n) (hr1 : 1 ≤ r)
    (hrn : (r : ℝ) / n ≤ 1 / 2) :
    ((ball x r).card : ℝ) ≤ Real.exp (n * Real.binEntropy ((r : ℝ) / n)) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set p : ℝ := (r : ℝ) / n with hp
  have hp0 : 0 < p := div_pos (by exact_mod_cast (show 0 < r by omega)) hnR
  have hp1 : p ≤ 1 - p := by linarith
  have hrn' : r ≤ n := by
    have h1 : (r : ℝ) ≤ n / 2 := by
      have := (div_le_iff₀ hnR).mp hrn
      linarith
    exact_mod_cast (by linarith : (r : ℝ) ≤ n)
  -- the product weights `W y = p^{d(x,y)} (1-p)^{n-d(x,y)}` sum to one
  set W : Cube n → ℝ := fun y => ∏ i, (if x i = y i then 1 - p else p) with hW
  have hWsum : ∑ y : Cube n, W y = 1 := by
    rw [hW]
    simp only
    rw [(Fintype.prod_sum (fun i b => if x i = b then 1 - p else p)).symm]
    apply Finset.prod_eq_one
    intro i _
    rw [Fintype.sum_bool]
    cases x i <;> simp
  have hW0 : ∀ y, 0 ≤ W y := fun y =>
    Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
  have hWd : ∀ y, W y = p ^ (hammingDist x y) * (1 - p) ^ (n - hammingDist x y) := by
    intro y
    rw [hW]
    simp only
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
    have h := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (fun i => x i = y i)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have hd : hammingDist x y = (univ.filter fun i => ¬ x i = y i).card := rfl
    rw [hd]
    congr 2
    omega
  have hWlow : ∀ y ∈ ball x r, p ^ r * (1 - p) ^ (n - r) ≤ W y := by
    intro y hy
    have hd : hammingDist x y ≤ r := (Finset.mem_filter.mp hy).2
    rw [hWd]
    have e1 : p ^ r = p ^ hammingDist x y * p ^ (r - hammingDist x y) := by
      rw [← pow_add]
      congr 1
      omega
    have e2 : (1 - p) ^ (n - hammingDist x y)
        = (1 - p) ^ (r - hammingDist x y) * (1 - p) ^ (n - r) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e1, e2]
    have hle : p ^ (r - hammingDist x y) ≤ (1 - p) ^ (r - hammingDist x y) :=
      pow_le_pow_left₀ hp0.le hp1 _
    have hpd : 0 ≤ p ^ hammingDist x y := pow_nonneg hp0.le _
    have hq : 0 ≤ (1 - p) ^ (n - r) := pow_nonneg (by linarith) _
    calc p ^ hammingDist x y * p ^ (r - hammingDist x y) * (1 - p) ^ (n - r)
        ≤ p ^ hammingDist x y * (1 - p) ^ (r - hammingDist x y) * (1 - p) ^ (n - r) := by
          gcongr
      _ = p ^ hammingDist x y * ((1 - p) ^ (r - hammingDist x y) * (1 - p) ^ (n - r)) := by
          ring
  have hcount : ((ball x r).card : ℝ) * (p ^ r * (1 - p) ^ (n - r)) ≤ 1 := by
    calc ((ball x r).card : ℝ) * (p ^ r * (1 - p) ^ (n - r))
        = ∑ _y ∈ ball x r, p ^ r * (1 - p) ^ (n - r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ ball x r, W y := Finset.sum_le_sum hWlow
      _ ≤ ∑ y : Cube n, W y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hW0 y
      _ = 1 := hWsum
  -- `p^r (1-p)^{n-r} = exp(-n H(p))` for `p = r/n`
  have hexp : p ^ r * (1 - p) ^ (n - r) = Real.exp (-(n * Real.binEntropy p)) := by
    have hp1' : 0 < 1 - p := by linarith
    have hr : (r : ℝ) = n * p := by rw [hp]; field_simp
    have hnr : ((n - r : ℕ) : ℝ) = n * (1 - p) := by rw [Nat.cast_sub hrn', hr]; ring
    have h1 : p ^ r = Real.exp (r * Real.log p) := by rw [Real.exp_nat_mul, Real.exp_log hp0]
    have h2 : (1 - p) ^ (n - r) = Real.exp (((n - r : ℕ) : ℝ) * Real.log (1 - p)) := by
      rw [Real.exp_nat_mul, Real.exp_log hp1']
    rw [h1, h2, ← Real.exp_add, Real.binEntropy, Real.log_inv, Real.log_inv, hr, hnr]
    congr 1
    ring
  rw [hexp] at hcount
  calc ((ball x r).card : ℝ)
      = (ball x r).card * Real.exp (-(n * Real.binEntropy p)) *
          Real.exp (n * Real.binEntropy p) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ ≤ 1 * Real.exp (n * Real.binEntropy p) := by gcongr
    _ = Real.exp (n * Real.binEntropy p) := one_mul _

/-- **Lemma 5.3** (Search-ball volume in the correlated-pair regime), arXiv:2604.12131v1,
p. 25 (PDF 27).

Fix `k ≥ 1` and `η ∈ (0, 1)`. There are `g = o(n)` and `n₀` such that for all `n ≥ n₀` and all
`x ∈ {−1, 1}^n`: `|B(x, r^ns_η)| ≤ 2^{h(q_η)n + g(n)}`. -/
theorem solution (k : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ g : ℕ → ℝ, IsLittleON g ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : Cube n,
      ((ball x (rNs k n η)).card : ℝ) ≤ 2 ^ (h (qEta k η) * n + g n) := by
  classical
  set q := qEta k η with hqdef
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ha0 : 0 < (1 - η) ^ ((1 : ℝ) / k) := Real.rpow_pos_of_pos (by linarith) _
  have ha1 : (1 - η) ^ ((1 : ℝ) / k) < 1 :=
    Real.rpow_lt_one (by linarith) (by linarith) (by positivity)
  have hq0 : 0 < q := by rw [hqdef, qEta]; linarith
  have hq1 : q < 1 / 2 := by rw [hqdef, qEta]; linarith
  set p : ℕ → ℝ := fun n => (rNs k n η : ℝ) / n with hpdef
  -- `p n → q`
  have hplim : Tendsto p atTop (𝓝 q) := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) / 3) / n) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      simp only [Function.comp]
      rw [show (-(1 / 3 : ℝ)) = (2 / 3 : ℝ) - 1 by norm_num, Real.rpow_sub hn', Real.rpow_one]
    have hup : Tendsto (fun n : ℕ => q + 2 * ((n : ℝ) ^ ((2 : ℝ) / 3) / n) + 1 / (n : ℝ))
        atTop (𝓝 q) := by
      have := ((hpow.const_mul 2).const_add q).add tendsto_one_div_atTop_nhds_zero_nat
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      simp only [hpdef, rNs]
      rw [le_div_iff₀ hn']
      have h1 := Nat.le_ceil (q * n + 2 * (n : ℝ) ^ ((2 : ℝ) / 3))
      have h2 : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hn'.le _
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      simp only [hpdef, rNs]
      rw [div_le_iff₀ hn']
      have h2 : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hn'.le _
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ q * n + 2 * (n : ℝ) ^ ((2 : ℝ) / 3) by positivity)
      have e : (q + 2 * ((n : ℝ) ^ ((2 : ℝ) / 3) / n) + 1 / n) * n
          = q * n + 2 * (n : ℝ) ^ ((2 : ℝ) / 3) + 1 := by
        field_simp
      rw [e]
      linarith
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨fun n => n * (h (p n) - h q), ?_, ?_⟩
  · -- the correction is `o(n)`
    unfold IsLittleON
    have hcont : Tendsto (fun n => h (p n) - h q) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => Real.binEntropy (p n)) atTop (𝓝 (Real.binEntropy q)) :=
        (Real.binEntropy_continuous.tendsto q).comp hplim
      have h2 : Tendsto (fun n => h (p n)) atTop (𝓝 (h q)) := by
        unfold h
        exact h1.div_const _
      simpa using h2.sub_const (h q)
    refine hcont.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  · have hev : ∀ᶠ n in atTop, p n < 1 / 2 := (tendsto_order.1 hplim).2 _ hq1
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
    refine ⟨n₀, fun n hn x => ?_⟩
    obtain ⟨hpn, hn1⟩ := hn₀ n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hr1 : 1 ≤ rNs k n η := by
      unfold rNs
      rw [Nat.one_le_ceil_iff]
      have h2 : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn' _
      positivity
    have hb := ball_card_le x (rNs k n η) (by omega) hr1 hpn.le
    show ((ball x (rNs k n η)).card : ℝ) ≤ 2 ^ (h q * n + n * (h (p n) - h q))
    have e : (2 : ℝ) ^ (h q * n + n * (h (p n) - h q))
        = Real.exp (n * Real.binEntropy ((rNs k n η : ℝ) / n)) := by
      rw [Real.rpow_def_of_pos two_pos]
      congr 1
      simp only [h, hpdef]
      field_simp
      ring
    rw [e]
    exact hb

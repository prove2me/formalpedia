-- Prove2me | solution 1 for TeleDriving.AsymRich.lemma5
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T18:12:53.969538+00:00
-- url     : https://prove2.me/submissions/d30f083f-b243-423b-b77c-6678724bb64f

import Mathlib
import Definitions.hex_0a.hex_9a.Def_TeleDriving_ScarceFleet_Model
set_option autoImplicit false
namespace TeleDriving.AsymRich


lemma upper_pt (W : ℕ → ℝ) (r : ℝ) (j0 n : ℕ)
    (hstep : ∀ k, j0 < k → k ≤ n → W k ≤ r * W (k-1)) (hr : 0 ≤ r) :
    ∀ i, j0 ≤ i → i ≤ n → W i ≤ r^(i-j0) * W j0 := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => intro _; simp
  | succ i hi ih =>
    intro hin
    have h1 := hstep (i+1) (by omega) hin
    have h2 := ih (by omega)
    simp only [Nat.add_sub_cancel] at h1
    calc W (i+1) ≤ r * W i := h1
      _ ≤ r * (r^(i-j0) * W j0) := by gcongr
      _ = r^(i+1-j0) * W j0 := by
        rw [show i+1-j0 = (i-j0)+1 by omega]; ring

lemma upper_sum (W : ℕ → ℝ) (r : ℝ) (j0 i0 n : ℕ) (hr0 : 0 < r) (hr1 : r < 1)
    (hW : ∀ k, 0 ≤ W k)
    (hstep : ∀ k, j0 < k → k ≤ n → W k ≤ r * W (k-1)) (hj : j0 ≤ i0) (hn : i0 ≤ n + 1) :
    ∑ i ∈ Finset.Icc i0 n, W i ≤ W j0 * (r^(i0-j0) / (1 - r)) := by
  have hpt := upper_pt W r j0 n hstep hr0.le
  have h1 : ∑ i ∈ Finset.Icc i0 n, W i ≤ ∑ i ∈ Finset.Icc i0 n, (W j0 / r^j0) * r^i := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hh := hpt i (by omega) hi.2
    have e : r^i = r^(i-j0) * r^j0 := by rw [← pow_add]; congr 1; omega
    rw [e]
    have : (0:ℝ) < r^j0 := pow_pos hr0 _
    field_simp
    linarith
  have h2 : ∑ i ∈ Finset.Icc i0 n, r^i ≤ r^i0 / (1 - r) := by
    calc ∑ i ∈ Finset.Icc i0 n, r^i ≤ ∑ i ∈ Finset.Ico i0 (n+1), r^i := by
          apply le_of_eq; congr 1
      _ ≤ r^i0 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0.le hr1
  have hWj := hW j0
  have hrj : (0:ℝ) < r^j0 := pow_pos hr0 _
  calc ∑ i ∈ Finset.Icc i0 n, W i ≤ ∑ i ∈ Finset.Icc i0 n, (W j0 / r^j0) * r^i := h1
    _ = (W j0 / r^j0) * ∑ i ∈ Finset.Icc i0 n, r^i := by rw [← Finset.mul_sum]
    _ ≤ (W j0 / r^j0) * (r^i0 / (1 - r)) := by gcongr
    _ = W j0 * (r^(i0-j0) / (1 - r)) := by
        have e : r^i0 = r^(i0-j0) * r^j0 := by rw [← pow_add]; congr 1; omega
        rw [e]; field_simp

lemma lower_pt (W : ℕ → ℝ) (S : ℝ) (j1 : ℕ)
    (hstep : ∀ k, 1 ≤ k → k ≤ j1 → W (k-1) ≤ S * W k) (hS : 0 ≤ S) (hW : ∀ k, 0 ≤ W k) :
    ∀ d i, i + d = j1 → W i ≤ S^d * W j1 := by
  intro d
  induction d with
  | zero => intro i hi; simp at hi; subst hi; simp
  | succ d ih =>
    intro i hi
    have h1 := hstep (i+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    have h2 := ih (i+1) (by omega)
    calc W i ≤ S * W (i+1) := h1
      _ ≤ S * (S^d * W j1) := by gcongr
      _ = S^(d+1) * W j1 := by ring

lemma lower_sum (W : ℕ → ℝ) (S : ℝ) (j1 i1 : ℕ) (hS0 : 0 < S) (hS1 : S < 1)
    (hW : ∀ k, 0 ≤ W k)
    (hstep : ∀ k, 1 ≤ k → k ≤ j1 → W (k-1) ≤ S * W k) (hj : i1 ≤ j1) :
    ∑ i ∈ Finset.range (i1+1), W i ≤ W j1 * (S^(j1-i1) / (1 - S)) := by
  have hpt := lower_pt W S j1 hstep hS0.le hW
  have h1 : ∑ i ∈ Finset.range (i1+1), W i ≤ ∑ i ∈ Finset.range (i1+1), (W j1 * S^(j1-i1)) * S^(i1-i) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    have := hpt (j1 - i) i (by omega)
    calc W i ≤ S^(j1-i) * W j1 := this
      _ = (W j1 * S^(j1-i1)) * S^(i1-i) := by
        rw [show j1 - i = (j1-i1) + (i1-i) by omega, pow_add]; ring
  have h2 : ∑ i ∈ Finset.range (i1+1), S^(i1-i) ≤ 1 / (1 - S) := by
    have hr := Finset.sum_range_reflect (fun t => S^t) (i1+1)
    simp only [Nat.add_sub_cancel] at hr
    rw [hr]
    have := geom_sum_Ico_le_of_lt_one (x := S) (m := 0) (n := i1+1) hS0.le hS1
    simpa [Finset.sum_Ico_eq_sum_range] using this
  calc ∑ i ∈ Finset.range (i1+1), W i ≤ _ := h1
    _ = (W j1 * S^(j1-i1)) * ∑ i ∈ Finset.range (i1+1), S^(i1-i) := by rw [← Finset.mul_sum]
    _ ≤ (W j1 * S^(j1-i1)) * (1 / (1 - S)) := by
        have := hW j1
        have : 0 ≤ W j1 * S^(j1-i1) := by positivity
        gcongr
    _ = _ := by ring



open TeleDriving.ScarceFleet

lemma mu_pos (s : ℝ) (hs : 0 < s) (m : ℕ) (q : ℝ) : 0 < muBesbes s m q := by
  unfold muBesbes
  have : 0 ≤ s / Real.sqrt ((m:ℝ) - q + 1) := div_nonneg hs.le (Real.sqrt_nonneg _)
  positivity

lemma weight_succ (mu : ℕ → ℝ → ℝ) (lam : ℝ) (m j : ℕ) :
    weight mu lam m (j+1) = weight mu lam m j * rho mu lam m ((j+1 : ℕ) : ℝ) := by
  unfold weight
  rw [Finset.prod_Icc_succ_top (by omega)]

lemma weight_nonneg (s lam : ℝ) (hs : 0 < s) (hl : 0 < lam) (m k : ℕ) :
    0 ≤ weight (muBesbes s) lam m k := by
  unfold weight
  apply Finset.prod_nonneg
  intro j _
  unfold rho
  have := mu_pos s hs m (j:ℝ)
  have : (0:ℝ) ≤ j := Nat.cast_nonneg _
  positivity

lemma rho_val (s lam : ℝ) (hs : 0 < s) (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ∃ w : ℝ, 1 ≤ w ∧ w ^ 2 = (m:ℝ) + 1 - k ∧
      rho (muBesbes s) lam m (k:ℝ) = (lam * s + lam * s / w) / k := by
  have h1 : (1:ℝ) ≤ (m:ℝ) - k + 1 := by
    have : (k:ℝ) ≤ m := by exact_mod_cast hkm
    linarith
  refine ⟨Real.sqrt ((m:ℝ) - k + 1), Real.one_le_sqrt.2 h1, ?_, ?_⟩
  · rw [Real.sq_sqrt (by linarith)]; ring
  · have hw : 0 < Real.sqrt ((m:ℝ) - k + 1) := Real.sqrt_pos.2 (by linarith)
    have hk : (0:ℝ) < k := by exact_mod_cast hk1
    unfold rho muBesbes
    have : s / Real.sqrt ((m:ℝ) - k + 1) + s ≠ 0 := by positivity
    field_simp
    ring

set_option maxHeartbeats 1600000 in
/-- main bound for one value of lam -/
lemma bound_at (s lam eps : ℝ) (m : ℕ) (q : ℝ) (hs : 0 < s) (hl : 0 < lam) (he : 0 < eps)
    (haq : lam * s ≤ q) (H2 : (1 + eps) * q + 64 / eps ^ 2 ≤ m)
    (H3 : (1 - min eps 1 / 8) * q ≤ lam * s) :
    (∑ i ∈ Finset.Icc ⌊(1 + eps / 2) * q⌋₊ ⌊(1 + eps) * q⌋₊,
          piMN (muBesbes s) lam m ⌊(1 + eps) * q⌋₊ i +
        ∑ i ∈ Finset.range (⌊(1 - eps / 2) * q⌋₊ + 1),
          piMN (muBesbes s) lam m ⌊(1 + eps) * q⌋₊ i) ≤
      (((1 + eps / 8) / (1 + eps / 4)) ^ (⌊(1 + eps / 2) * q⌋₊ - ⌊(1 + eps / 4) * q⌋₊) /
          (1 - (1 + eps / 8) / (1 + eps / 4)) +
        ((1 - min eps 1 / 4) / (1 - min eps 1 / 8)) ^
            (⌊(1 - min eps 1 / 4) * q⌋₊ - ⌊(1 - min eps 1 / 2) * q⌋₊) /
          (1 - (1 - min eps 1 / 4) / (1 - min eps 1 / 8))) := by
  have hq : 0 < q := lt_of_lt_of_le (mul_pos hl hs) haq
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min eps 1 := ⟨_, rfl⟩
  rw [← hδ] at H3 ⊢
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min he one_pos
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_right _ _
  have hδe : δ ≤ eps := by rw [hδ]; exact min_le_left _ _
  obtain ⟨a, ha⟩ : ∃ a, a = lam * s := ⟨_, rfl⟩
  rw [← ha] at haq H3
  have ha0 : 0 < a := by rw [ha]; exact mul_pos hl hs
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊(1 + eps) * q⌋₊ := ⟨_, rfl⟩
  rw [← hn]
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ, W = weight (muBesbes s) lam m := ⟨_, rfl⟩
  have hWn : ∀ k, 0 ≤ W k := fun k => by rw [hW]; exact weight_nonneg s lam hs hl m k
  have hn1 : (n : ℝ) ≤ (1 + eps) * q := by rw [hn]; exact Nat.floor_le (by positivity)
  have h64 : (0:ℝ) ≤ 64 / eps ^ 2 := by positivity
  have hnm : n ≤ m := by
    have : (n:ℝ) ≤ m := by linarith
    exact_mod_cast this
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + ∑ i ∈ Finset.Icc 1 n, W i := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ i ∈ Finset.Icc 1 n, W i := Finset.sum_nonneg (fun i _ => hWn i)
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  have hDW : ∀ j, j ≤ n → W j ≤ D := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      have : W 0 = 1 := by rw [hW]; simp [weight]
      rw [this]; exact hD1
    · have := Finset.single_le_sum (f := W) (fun i _ => hWn i) (Finset.mem_Icc.2 ⟨h0, hj⟩)
      rw [hD]; linarith
  have hpi : ∀ i, piMN (muBesbes s) lam m n i = W i / D := by
    intro i; unfold piMN; rw [hD, hW]
  have hpi0 : ∀ i, 0 ≤ piMN (muBesbes s) lam m n i := by
    intro i; rw [hpi]; exact div_nonneg (hWn i) (by linarith)
  have hWs : ∀ j, W (j+1) = W j * rho (muBesbes s) lam m ((j+1 : ℕ) : ℝ) := by
    intro j; rw [hW]; exact weight_succ _ _ _ _
  -- constants
  obtain ⟨r, hr⟩ : ∃ r, r = (1 + eps / 8) / (1 + eps / 4) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (1 - δ / 4) / (1 - δ / 8) := ⟨_, rfl⟩
  rw [← hr, ← hS]
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; linarith
  have hS0 : 0 < S := by rw [hS]; apply div_pos <;> linarith
  have hS1 : S < 1 := by rw [hS, div_lt_one (by linarith)]; linarith
  -- upper step
  have hup : ∀ k, ⌊(1 + eps / 4) * q⌋₊ < k → k ≤ n → W k ≤ r * W (k-1) := by
    intro k hk hkn
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨w, hw1, hw2, hrho⟩ := rho_val s lam hs m (j+1) (by omega) (by omega)
    rw [hWs j]
    simp only [Nat.add_sub_cancel]
    rw [hrho]
    rw [← ha]
    have hk1 : (1 + eps / 4) * q < ((j + 1 : ℕ) : ℝ) := by
      have h1 := Nat.lt_floor_add_one ((1 + eps / 4) * q)
      have h2 : ((⌊(1 + eps / 4) * q⌋₊ + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      push_cast at h2 ⊢; linarith
    have hkn' : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hkn
    have hw8 : 8 / eps ≤ w := by
      by_contra hcon
      push_neg at hcon
      have hw0 : 0 ≤ w := by linarith
      have : w ^ 2 < (8 / eps) ^ 2 := by nlinarith
      have e : (8 / eps) ^ 2 = 64 / eps ^ 2 := by field_simp; norm_num
      rw [e] at this
      push_cast at hw2 hkn'
      linarith
    have hwa : a / w ≤ a * (eps / 8) := by
      rw [div_le_iff₀ (by linarith [show 0 < 8 / eps by positivity])]
      have : a * (eps / 8) * w ≥ a * (eps / 8) * (8 / eps) := by gcongr
      have e : a * (eps / 8) * (8 / eps) = a := by field_simp
      linarith
    have hkpos : (0:ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hW0 := hWn j
    have key : (a + a / w) / ((j + 1 : ℕ) : ℝ) ≤ r := by
      rw [div_le_iff₀ hkpos]
      have e : r * (1 + eps / 4) = 1 + eps / 8 := by rw [hr]; field_simp
      have : r * (1 + eps / 4) * q ≤ r * ((j + 1 : ℕ) : ℝ) := by
        rw [mul_assoc]; gcongr
      nlinarith
    calc W j * ((a + a / w) / ((j + 1 : ℕ) : ℝ)) ≤ W j * r := by gcongr
      _ = r * W j := by ring
  -- lower step
  have hlo : ∀ k, 1 ≤ k → k ≤ ⌊(1 - δ / 4) * q⌋₊ → W (k-1) ≤ S * W k := by
    intro k hk1 hkj
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj1 : ⌊(1 - δ / 4) * q⌋₊ ≤ n := by
      rw [hn]; apply Nat.floor_le_floor; nlinarith
    obtain ⟨w, hw1, hw2, hrho⟩ := rho_val s lam hs m (j+1) (by omega) (by omega)
    rw [hWs j]
    simp only [Nat.add_sub_cancel]
    rw [hrho]
    rw [← ha]
    have hkq : ((j + 1 : ℕ) : ℝ) ≤ (1 - δ / 4) * q := by
      have : ((j + 1 : ℕ) : ℝ) ≤ (⌊(1 - δ / 4) * q⌋₊ : ℝ) := by exact_mod_cast hkj
      have h2 : (⌊(1 - δ / 4) * q⌋₊ : ℝ) ≤ (1 - δ / 4) * q := Nat.floor_le (by nlinarith)
      linarith
    have hkpos : (0:ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hSa : ((j + 1 : ℕ) : ℝ) ≤ S * a := by
      have : S * (1 - δ / 8) = 1 - δ / 4 := by rw [hS]; exact div_mul_cancel₀ _ (ne_of_gt (by linarith))
      have h3 : S * ((1 - δ / 8) * q) ≤ S * a := by gcongr
      nlinarith
    have hrho1 : 1 ≤ S * ((a + a / w) / ((j + 1 : ℕ) : ℝ)) := by
      have hw0 : 0 ≤ a / w := by positivity
      have : S * a / ((j + 1 : ℕ) : ℝ) ≤ S * ((a + a / w) / ((j + 1 : ℕ) : ℝ)) := by
        rw [mul_div_assoc]; gcongr; linarith
      have h4 : 1 ≤ S * a / ((j + 1 : ℕ) : ℝ) := by rw [le_div_iff₀ hkpos]; linarith
      linarith
    have hW0 := hWn j
    calc W j = W j * 1 := by ring
      _ ≤ W j * (S * ((a + a / w) / ((j + 1 : ℕ) : ℝ))) := by gcongr
      _ = S * (W j * ((a + a / w) / ((j + 1 : ℕ) : ℝ))) := by ring
  have hjn : ⌊(1 + eps / 4) * q⌋₊ ≤ ⌊(1 + eps / 2) * q⌋₊ := Nat.floor_le_floor (by nlinarith)
  have hin : ⌊(1 + eps / 2) * q⌋₊ ≤ n := by
    rw [hn]; apply Nat.floor_le_floor; nlinarith
  have hU := upper_sum W r ⌊(1 + eps / 4) * q⌋₊ ⌊(1 + eps / 2) * q⌋₊ n hr0 hr1 hWn hup hjn (by omega)
  have hL := lower_sum W S ⌊(1 - δ / 4) * q⌋₊ ⌊(1 - δ / 2) * q⌋₊ hS0 hS1 hWn hlo
    (Nat.floor_le_floor (by nlinarith))
  have hDpos : 0 < D := by linarith
  have hT0 : 0 ≤ r ^ (⌊(1 + eps / 2) * q⌋₊ - ⌊(1 + eps / 4) * q⌋₊) / (1 - r) := by
    apply div_nonneg (by positivity); linarith
  have hT1 : 0 ≤ S ^ (⌊(1 - δ / 4) * q⌋₊ - ⌊(1 - δ / 2) * q⌋₊) / (1 - S) := by
    apply div_nonneg (by positivity); linarith
  have hj0n : ⌊(1 + eps / 4) * q⌋₊ ≤ n := le_trans hjn hin
  have hj1n : ⌊(1 - δ / 4) * q⌋₊ ≤ n := by
    rw [hn]; apply Nat.floor_le_floor; nlinarith
  have e1 : ∑ i ∈ Finset.Icc ⌊(1 + eps / 2) * q⌋₊ n, piMN (muBesbes s) lam m n i
      ≤ r ^ (⌊(1 + eps / 2) * q⌋₊ - ⌊(1 + eps / 4) * q⌋₊) / (1 - r) := by
    simp only [hpi]
    rw [← Finset.sum_div, div_le_iff₀ hDpos]
    calc ∑ i ∈ Finset.Icc ⌊(1 + eps / 2) * q⌋₊ n, W i
        ≤ W ⌊(1 + eps / 4) * q⌋₊ * (r ^ (⌊(1 + eps / 2) * q⌋₊ - ⌊(1 + eps / 4) * q⌋₊) / (1 - r)) := hU
      _ ≤ D * (r ^ (⌊(1 + eps / 2) * q⌋₊ - ⌊(1 + eps / 4) * q⌋₊) / (1 - r)) := by
          gcongr; exact hDW _ hj0n
      _ = _ := by ring
  have e2 : ∑ i ∈ Finset.range (⌊(1 - eps / 2) * q⌋₊ + 1), piMN (muBesbes s) lam m n i
      ≤ S ^ (⌊(1 - δ / 4) * q⌋₊ - ⌊(1 - δ / 2) * q⌋₊) / (1 - S) := by
    have hsub : ∑ i ∈ Finset.range (⌊(1 - eps / 2) * q⌋₊ + 1), piMN (muBesbes s) lam m n i
        ≤ ∑ i ∈ Finset.range (⌊(1 - δ / 2) * q⌋₊ + 1), piMN (muBesbes s) lam m n i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · apply Finset.range_mono
        have : ⌊(1 - eps / 2) * q⌋₊ ≤ ⌊(1 - δ / 2) * q⌋₊ := Nat.floor_le_floor (by nlinarith)
        omega
      · intro i _ _; exact hpi0 i
    refine hsub.trans ?_
    simp only [hpi]
    rw [← Finset.sum_div, div_le_iff₀ hDpos]
    calc ∑ i ∈ Finset.range (⌊(1 - δ / 2) * q⌋₊ + 1), W i
        ≤ W ⌊(1 - δ / 4) * q⌋₊ * (S ^ (⌊(1 - δ / 4) * q⌋₊ - ⌊(1 - δ / 2) * q⌋₊) / (1 - S)) := hL
      _ ≤ D * (S ^ (⌊(1 - δ / 4) * q⌋₊ - ⌊(1 - δ / 2) * q⌋₊) / (1 - S)) := by
          gcongr; exact hDW _ hj1n
      _ = _ := by ring
  linarith



open Filter in
theorem q3_ratio (s alpha : ℝ) (hs : 0 < s) (ha : 2 < alpha) (q3 : ℝ → ℝ)
    (hq3 : ∀ᶠ lam in Filter.atTop, lam * s ≤ q3 lam ∧ q3 lam ≤ (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q3 lam) = 1) :
    Filter.Tendsto (fun lam : ℝ => lam * s / q3 lam) Filter.atTop (nhds 1) := by
  set c : ℝ := (alpha - 2) * s with hc
  have hcpos : 0 < c := mul_pos (by linarith) hs
  have hB : Tendsto (fun lam : ℝ => 1 / Real.sqrt (c * lam)) atTop (nhds 0) := by
    have h1 : Tendsto (fun lam : ℝ => Real.sqrt (c * lam)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hcpos)
    have := h1.inv_tendsto_atTop
    refine this.congr (fun x => ?_)
    simp
  have hlow : Tendsto (fun lam : ℝ => 1 - 1 / Real.sqrt (c * lam)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hq3, eventually_gt_atTop (0:ℝ), eventually_gt_atTop (1 / c)] with lam h hl hl2
    obtain ⟨h1, h2, h3⟩ := h
    set m := TeleDriving.ScarceFleet.mLam alpha s lam with hm
    have hmf : alpha * lam * s - 1 ≤ (m : ℝ) := by
      have := Nat.lt_floor_add_one (alpha * lam * s)
      simp only [hm, TeleDriving.ScarceFleet.mLam]; linarith
    have hq0 : 0 < q3 lam := lt_of_lt_of_le (mul_pos hl hs) h1
    set w := Real.sqrt ((m : ℝ) - q3 lam + 1) with hw
    unfold TeleDriving.ScarceFleet.rho TeleDriving.ScarceFleet.muBesbes at h3
    have hwpos : 0 < w := by
      apply Real.sqrt_pos.2
      linarith
    have hden : 0 < s / w + s := by positivity
    have hq : q3 lam = lam * (s / w + s) := by
      rw [← hw] at h3
      have hne : q3 lam * (1 / (s / w + s)) ≠ 0 := by
        intro h0; rw [h0] at h3; simp at h3
      rw [div_eq_one_iff_eq hne] at h3
      field_simp at h3 ⊢
      linarith
    have hqle : q3 lam ≤ 2 * (lam * s) := by
      rw [hq]
      have : s / w ≤ s := by
        have : 1 ≤ w := by
          rw [hw]; apply Real.one_le_sqrt.2; linarith
        rw [div_le_iff₀ hwpos]; nlinarith
      nlinarith
    have hwsq : c * lam ≤ w ^ 2 := by
      rw [hw, Real.sq_sqrt (by linarith)]
      rw [hc]; nlinarith
    have hsq : Real.sqrt (c * lam) ≤ w := Real.sqrt_le_iff.2 ⟨hwpos.le, hwsq⟩
    have hsqpos : 0 < Real.sqrt (c * lam) := Real.sqrt_pos.2 (mul_pos hcpos hl)
    have ht : 1 / w ≤ 1 / Real.sqrt (c * lam) := one_div_le_one_div_of_le hsqpos hsq
    have hr : lam * s / q3 lam = 1 / (1 / w + 1) := by
      rw [hq]; field_simp
    rw [hr]
    have hp : 0 < 1 / w := by positivity
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_pos hp hp]
  · filter_upwards [hq3, eventually_gt_atTop (0:ℝ)] with lam h hl
    obtain ⟨h1, -, -⟩ := h
    have hq0 : 0 < q3 lam := lt_of_lt_of_le (mul_pos hl hs) h1
    exact (div_le_one hq0).2 h1

lemma piMN_nonneg (s lam : ℝ) (hs : 0 < s) (hl : 0 < lam) (m n i : ℕ) :
    0 ≤ TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam m n i := by
  unfold TeleDriving.ScarceFleet.piMN
  apply div_nonneg (weight_nonneg s lam hs hl m i)
  have : 0 ≤ ∑ k ∈ Finset.Icc 1 n, TeleDriving.ScarceFleet.weight (TeleDriving.ScarceFleet.muBesbes s) lam m k :=
    Finset.sum_nonneg (fun k _ => weight_nonneg s lam hs hl m k)
  linarith

lemma floor_gap (x y : ℝ) (b : ℕ) (hy : 0 ≤ y) (h : y + b ≤ x) : ⌊y⌋₊ + b ≤ ⌊x⌋₊ := by
  apply Nat.le_floor
  push_cast
  have := Nat.floor_le hy
  linarith

open Filter in
theorem main (s alpha : ℝ) (hs : 0 < s) (ha : 2 < alpha) (q3 : ℝ → ℝ)
    (hq3 : ∀ᶠ lam in Filter.atTop, lam * s ≤ q3 lam ∧ q3 lam ≤ (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q3 lam) = 1)
    (eps : ℝ) (he0 : 0 < eps) (he1 : eps < alpha - 1) :
    Filter.Tendsto (fun lam : ℝ =>
      ∑ i ∈ Finset.Icc ⌊(1 + eps / 2) * q3 lam⌋₊ ⌊(1 + eps) * q3 lam⌋₊,
          TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊(1 + eps) * q3 lam⌋₊ i +
        ∑ i ∈ Finset.range (⌊(1 - eps / 2) * q3 lam⌋₊ + 1),
          TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊(1 + eps) * q3 lam⌋₊ i)
      Filter.atTop (nhds 0) := by
  have hrat := q3_ratio s alpha hs ha q3 hq3
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min eps 1 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min he0 one_pos
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_right _ _
  obtain ⟨r, hr⟩ : ∃ r, r = (1 + eps / 8) / (1 + eps / 4) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (1 - δ / 4) / (1 - δ / 8) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; linarith
  have hS0 : 0 < S := by rw [hS]; apply div_pos <;> linarith
  have hS1 : S < 1 := by rw [hS, div_lt_one (by linarith)]; linarith
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = 2 * (1 + eps) / (alpha + 1 + eps) := ⟨_, rfl⟩
  have hc01 : c0 < 1 := by rw [hc0, div_lt_one (by linarith)]; linarith
  have hc0pos : 0 < c0 := by rw [hc0]; positivity
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (alpha - 1 - eps) / 2 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have E3 := hrat.eventually_const_lt hc01
  have E4 := hrat.eventually_const_lt (show (1 - δ / 8) < 1 by linarith)
  have E5 := eventually_ge_atTop ((64 / eps ^ 2 + 1) / γ / s + 4 / (eps * s) + 4 / (δ * s))
  have E6 := eventually_gt_atTop (0:ℝ)
  have hbd : ∀ᶠ lam : ℝ in atTop,
      (∑ i ∈ Finset.Icc ⌊(1 + eps / 2) * q3 lam⌋₊ ⌊(1 + eps) * q3 lam⌋₊,
          TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊(1 + eps) * q3 lam⌋₊ i +
        ∑ i ∈ Finset.range (⌊(1 - eps / 2) * q3 lam⌋₊ + 1),
          TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊(1 + eps) * q3 lam⌋₊ i) ≤
      (r ^ (⌊(1 + eps / 2) * q3 lam⌋₊ - ⌊(1 + eps / 4) * q3 lam⌋₊) / (1 - r) +
        S ^ (⌊(1 - δ / 4) * q3 lam⌋₊ - ⌊(1 - δ / 2) * q3 lam⌋₊) / (1 - S)) := by
    filter_upwards [hq3, E3, E4, E5, E6] with lam h h3 h4 h5 hl
    obtain ⟨h1, h2, -⟩ := h
    set m := TeleDriving.ScarceFleet.mLam alpha s lam with hm
    have hq : 0 < q3 lam := lt_of_lt_of_le (mul_pos hl hs) h1
    have hmf : alpha * lam * s - 1 ≤ (m : ℝ) := by
      have := Nat.lt_floor_add_one (alpha * lam * s)
      simp only [hm, TeleDriving.ScarceFleet.mLam]; linarith
    have h3' : c0 * q3 lam < lam * s := by rwa [lt_div_iff₀ hq] at h3
    have h4' : (1 - δ / 8) * q3 lam ≤ lam * s := by
      have : (1 - δ / 8) * q3 lam < lam * s := by rwa [lt_div_iff₀ hq] at h4
      linarith
    have hX : (64 / eps ^ 2 + 1) / γ ≤ lam * s := by
      have h4s : 0 ≤ 4 / (eps * s) := by positivity
      have h5s : 0 ≤ 4 / (δ * s) := by positivity
      have : (64 / eps ^ 2 + 1) / γ / s ≤ lam := by linarith
      rw [div_le_iff₀ hs] at this; linarith
    have hX' : 64 / eps ^ 2 + 1 ≤ γ * (lam * s) := by
      rw [div_le_iff₀ hγ0] at hX; linarith
    have hH2 : (1 + eps) * q3 lam + 64 / eps ^ 2 ≤ m := by
      have e1 : (1 + eps) * (c0 * q3 lam) = 2 * (1 + eps) ^ 2 / (alpha + 1 + eps) * q3 lam := by
        rw [hc0]; field_simp
      have e2 : (1 + eps) * q3 lam < (alpha + 1 + eps) / 2 * (lam * s) := by
        have hc : c0 * ((alpha + 1 + eps) / 2) = 1 + eps := by rw [hc0]; field_simp
        have : (1 + eps) * (c0 * q3 lam) < (1 + eps) * (lam * s) := by gcongr
        nlinarith
      nlinarith
    exact bound_at s lam eps m (q3 lam) hs hl he0 h1 hH2 (by rw [← hδ]; exact h4') |>.trans_eq (by rw [← hδ, ← hr, ← hS])
  have hN : Tendsto (fun lam : ℝ => ⌊(1 + eps / 2) * q3 lam⌋₊ - ⌊(1 + eps / 4) * q3 lam⌋₊) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [hq3, eventually_gt_atTop (0:ℝ), eventually_ge_atTop ((b:ℝ) * 4 / (eps * s))] with lam h hl hb
    obtain ⟨h1, -, -⟩ := h
    have hq : 0 < q3 lam := lt_of_lt_of_le (mul_pos hl hs) h1
    have : b * 4 ≤ eps * (lam * s) := by
      rw [div_le_iff₀ (by positivity)] at hb; linarith
    have := floor_gap ((1 + eps / 2) * q3 lam) ((1 + eps / 4) * q3 lam) b (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left h1 he0.le])
    omega
  have hM : Tendsto (fun lam : ℝ => ⌊(1 - δ / 4) * q3 lam⌋₊ - ⌊(1 - δ / 2) * q3 lam⌋₊) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [hq3, eventually_gt_atTop (0:ℝ), eventually_ge_atTop ((b:ℝ) * 4 / (δ * s))] with lam h hl hb
    obtain ⟨h1, -, -⟩ := h
    have hq : 0 < q3 lam := lt_of_lt_of_le (mul_pos hl hs) h1
    have : b * 4 ≤ δ * (lam * s) := by
      rw [div_le_iff₀ (by positivity)] at hb; linarith
    have := floor_gap ((1 - δ / 4) * q3 lam) ((1 - δ / 2) * q3 lam) b
      (by apply mul_nonneg <;> linarith) (by nlinarith [mul_le_mul_of_nonneg_left h1 hδ0.le])
    omega
  have hB : Tendsto (fun lam : ℝ => r ^ (⌊(1 + eps / 2) * q3 lam⌋₊ - ⌊(1 + eps / 4) * q3 lam⌋₊) / (1 - r) +
        S ^ (⌊(1 - δ / 4) * q3 lam⌋₊ - ⌊(1 - δ / 2) * q3 lam⌋₊) / (1 - S)) atTop (nhds 0) := by
    have t1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp hN).div_const (1 - r)
    have t2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hS0.le hS1).comp hM).div_const (1 - S)
    simpa using t1.add t2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ hbd
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hl
  apply add_nonneg <;> exact Finset.sum_nonneg (fun i _ => piMN_nonneg s lam hs hl _ _ i)


end TeleDriving.AsymRich

theorem solution (s alpha : ℝ) (hs : 0 < s) (ha : 2 < alpha) (q3 : ℝ → ℝ)
    (hq3 : ∀ᶠ lam in Filter.atTop, lam * s ≤ q3 lam ∧ q3 lam ≤ (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q3 lam) = 1)
    (eps : ℝ) (he0 : 0 < eps) (he1 : eps < alpha - 1) :
    Filter.Tendsto (fun lam : ℝ =>
      ∑ i ∈ Finset.Icc ⌊(1 + eps / 2) * q3 lam⌋₊ ⌊(1 + eps) * q3 lam⌋₊,
          TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊(1 + eps) * q3 lam⌋₊ i +
        ∑ i ∈ Finset.range (⌊(1 - eps / 2) * q3 lam⌋₊ + 1),
          TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊(1 + eps) * q3 lam⌋₊ i)
      Filter.atTop (nhds 0) :=
  TeleDriving.AsymRich.main s alpha hs ha q3 hq3 eps he0 he1

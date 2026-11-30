-- Prove2me | solution 1 for DerivativeChainPrivate.clamped_quantile_gini_bound
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-28T17:15:15.165204+00:00
-- url     : https://prove2.me/submissions/30b0100a-d9b2-4578-9f35-d59474306514

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

private noncomputable def clampedPhi (lam s : ℝ) : ℝ :=
  if |s| ≤ 1 / lam then lam / 2 * s ^ 2 else |s| - 1 / (2 * lam)

private noncomputable def clampedF (lam s : ℝ) : ℝ :=
  let t := 1 / lam
  if s < -t then -(s ^ 2 / 2 + s * t / 2 + t ^ 2 / 6)
  else if s ≤ t then lam / 6 * s ^ 3
  else s ^ 2 / 2 - s * t / 2 + t ^ 2 / 6

private lemma clampedPhi_ge (lam y k : ℝ) (hlam : 0 < lam) (hk1 : -1 ≤ k) (hk2 : k ≤ 1) :
    k * y - k ^ 2 / (2 * lam) ≤ clampedPhi lam y := by
  unfold clampedPhi
  split_ifs with hyt
  · have hdiff : lam / 2 * y ^ 2 - (k * y - k ^ 2 / (2 * lam)) =
        1 / (2 * lam) * (k - lam * y) ^ 2 := by field_simp; ring
    have hnn : 0 ≤ 1 / (2 * lam) * (k - lam * y) ^ 2 := by positivity
    linarith
  · have hyt' : 1 / lam < |y| := not_le.mp hyt
    have hkabs : |k| ≤ 1 := abs_le.mpr ⟨hk1, hk2⟩
    have hky : k * y ≤ |k| * |y| := by
      calc k * y ≤ |k * y| := le_abs_self _
      _ = |k| * |y| := abs_mul _ _
    have h2 : |y| * (1 - |k|) ≤ |y| - k * y := by linarith
    have h3 : (1 - k ^ 2) / (2 * lam) ≤ (1 / lam) * (1 - |k|) := by
      have hsq : |k| ^ 2 = k ^ 2 := sq_abs k
      rw [div_le_iff₀ (by positivity)]
      have : (1 / lam) * (1 - |k|) * (2 * lam) = 2 * (1 - |k|) := by field_simp
      rw [this]; nlinarith
    have h4 : (1 / lam) * (1 - |k|) ≤ |y| * (1 - |k|) :=
      mul_le_mul_of_nonneg_right hyt'.le (by linarith)
    have hdiff : (|y| - 1 / (2 * lam)) - (k * y - k ^ 2 / (2 * lam)) =
        (|y| - k * y) - (1 - k ^ 2) / (2 * lam) := by
      field_simp; ring
    linarith

private lemma clampedF_left (lam y : ℝ) (hlam : 0 < lam) (hy : y ≤ -(1 / lam)) :
    clampedF lam y = -(y ^ 2 / 2 + y * (1 / lam) / 2 + (1 / lam) ^ 2 / 6) := by
  unfold clampedF
  dsimp only
  by_cases hlt : y < -(1 / lam)
  · rw [if_pos hlt]
  · have heq : y = -(1 / lam) := le_antisymm hy (not_lt.mp hlt)
    rw [if_neg hlt, if_pos (by linarith [div_pos one_pos hlam]), heq]
    field_simp; ring

private lemma clampedF_mid (lam y : ℝ) (hy1 : -(1 / lam) ≤ y) (hy2 : y ≤ 1 / lam) :
    clampedF lam y = lam / 6 * y ^ 3 := by
  unfold clampedF; dsimp only
  rw [if_neg (not_lt.mpr hy1), if_pos hy2]

private lemma clampedF_right (lam y : ℝ) (hlam : 0 < lam) (hy : 1 / lam ≤ y) :
    clampedF lam y = y ^ 2 / 2 - y * (1 / lam) / 2 + (1 / lam) ^ 2 / 6 := by
  unfold clampedF; dsimp only
  have ht_pos : 0 < 1 / lam := div_pos one_pos hlam
  by_cases hle : y ≤ 1 / lam
  · have heq : y = 1 / lam := le_antisymm hle hy
    rw [if_neg (by linarith), if_pos hle, heq]
    field_simp; ring
  · rw [if_neg (by linarith), if_neg hle]

private lemma clamped_midpoint_ineq (lam a b : ℝ) (hlam : 0 < lam) (hab : a ≤ b) :
    (b - a) * clampedPhi lam ((a + b) / 2) ≤ clampedF lam b - clampedF lam a := by
  set t : ℝ := 1 / lam with ht_def
  have ht_pos : 0 < t := div_pos one_pos hlam
  have hlam_t : lam * t = 1 := by rw [ht_def]; field_simp
  set c : ℝ := (a + b) / 2
  set m : ℝ := max (-1) (min 1 (lam * c))
  have hm_lo : -1 ≤ m := le_max_left _ _
  have hm_hi : m ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hφ_eq : clampedPhi lam c = m * c - m ^ 2 / (2 * lam) := by
    unfold clampedPhi
    dsimp only [m]
    by_cases hc1 : c < -t
    · have hlc : lam * c < -1 := by nlinarith
      rw [min_eq_right (by linarith), max_eq_left (by linarith),
        if_neg (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith)]
      field_simp
    · have hc1' : -t ≤ c := not_lt.mp hc1
      by_cases hc2 : c ≤ t
      · have hlc1 : -1 ≤ lam * c := by nlinarith
        have hlc2 : lam * c ≤ 1 := by nlinarith
        rw [min_eq_right hlc2, max_eq_right hlc1, if_pos (abs_le.mpr ⟨hc1', hc2⟩)]
        field_simp; ring
      · have hc2' : t < c := not_le.mp hc2
        have hlc : 1 < lam * c := by nlinarith
        rw [min_eq_left hlc.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
          if_neg (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith)]
        field_simp
  have hsub : ∀ x : ℝ, clampedPhi lam c + m * (x - c) ≤ clampedPhi lam x := by
    intro x
    have hge := clampedPhi_ge lam x m hlam hm_lo hm_hi
    linarith
  let H : ℝ → ℝ := fun x => clampedF lam x - (clampedPhi lam c * (x - c) + m / 2 * (x - c) ^ 2)
  have hH_L : ∀ x y : ℝ, x ≤ y → y ≤ -t → H x ≤ H y := by
    intro x y hxy hy
    dsimp [H]
    rw [clampedF_left lam x hlam (hxy.trans hy), clampedF_left lam y hlam hy]
    have hmid_le : (x + y) / 2 ≤ -t := by linarith
    have hφm : clampedPhi lam ((x + y) / 2) = -((x + y) / 2) - t / 2 := by
      unfold clampedPhi
      by_cases hlt : (x + y) / 2 < -t
      · rw [if_neg (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith), ht_def]
        ring
      · have heq : (x + y) / 2 = -t := le_antisymm hmid_le (not_lt.mp hlt)
        rw [if_pos (by rw [heq, abs_neg, abs_of_pos ht_pos]), heq, ht_def]
        field_simp; ring
    have hs := hsub ((x + y) / 2)
    rw [hφm, ht_def] at hs
    nlinarith
  have hH_M : ∀ x y : ℝ, -t ≤ x → x ≤ y → y ≤ t → H x ≤ H y := by
    intro x y hx hxy hy
    dsimp [H]
    rw [clampedF_mid lam x hx (hxy.trans hy), clampedF_mid lam y (hx.trans hxy) hy]
    have hφm : clampedPhi lam ((x + y) / 2) = lam / 2 * ((x + y) / 2) ^ 2 := by
      unfold clampedPhi
      rw [if_pos (abs_le.mpr ⟨by linarith, by linarith⟩)]
    have hs := hsub ((x + y) / 2)
    rw [hφm] at hs
    have hcub : lam / 6 * y ^ 3 - lam / 6 * x ^ 3 -
        (y - x) * (lam / 2 * ((x + y) / 2) ^ 2) = lam / 24 * (y - x) ^ 3 := by ring
    have hcub_nn : 0 ≤ lam / 24 * (y - x) ^ 3 := by
      have : 0 ≤ y - x := by linarith
      positivity
    nlinarith
  have hH_R : ∀ x y : ℝ, t ≤ x → x ≤ y → H x ≤ H y := by
    intro x y hx hxy
    dsimp [H]
    rw [clampedF_right lam x hlam hx, clampedF_right lam y hlam (hx.trans hxy)]
    have hmid_ge : t ≤ (x + y) / 2 := by linarith
    have hφm : clampedPhi lam ((x + y) / 2) = (x + y) / 2 - t / 2 := by
      unfold clampedPhi
      by_cases hgt : t < (x + y) / 2
      · rw [if_neg (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith), ht_def]
        ring
      · have heq : (x + y) / 2 = t := le_antisymm (not_lt.mp hgt) hmid_ge
        rw [if_pos (by rw [heq, abs_of_pos ht_pos]), heq, ht_def]
        field_simp; ring
    have hs := hsub ((x + y) / 2)
    rw [hφm, ht_def] at hs
    nlinarith
  have hHab : H a ≤ H b := by
    by_cases ha1 : a ≤ -t
    · by_cases hb1 : b ≤ -t
      · exact hH_L a b hab hb1
      · by_cases hb2 : b ≤ t
        · exact (hH_L a (-t) ha1 le_rfl).trans (hH_M (-t) b le_rfl (by linarith) hb2)
        · exact ((hH_L a (-t) ha1 le_rfl).trans (hH_M (-t) t le_rfl (by linarith) le_rfl)).trans
            (hH_R t b le_rfl (by linarith))
    · by_cases ha2 : a ≤ t
      · by_cases hb2 : b ≤ t
        · exact hH_M a b (by linarith) hab hb2
        · exact (hH_M a t (by linarith) ha2 le_rfl).trans (hH_R t b le_rfl (by linarith))
      · exact hH_R a b (by linarith) hab
  dsimp [H, c] at hHab
  linarith

theorem solution {n : ℕ} (hn : 0 < n)
    (r : Fin n → ℝ) (R : ℝ) (hR : 0 < R)
    (hmean : ∑ i : Fin n, r i = 0)
    (hr : ∀ i, |r i| ≤ R) :
    let V : ℝ := (∑ i : Fin n, (r i) ^ 2) / (n : ℝ)
    let v : ℝ := V / R ^ 2
    let G : ℝ := (∑ i : Fin n, ((2 * (i.val : ℝ) + 1 - (n : ℝ)) / (n : ℝ)) * r i) / (n : ℝ)
    G ≤ R * (if v ≤ (1 : ℝ) / 3 then Real.sqrt (v / 3) else (1 : ℝ) / 2 - (3 : ℝ) / 8 * (1 - v) ^ 2) := by
  intro V v G
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  let q : Fin n → ℝ := fun i => r i / R
  have hq : ∀ i, |q i| ≤ 1 := by
    intro i; dsimp [q]; rw [abs_div, abs_of_pos hR, div_le_one hR]; exact hr i
  let w : Fin n → ℝ := fun i => (2 * (i.val : ℝ) + 1 - (n : ℝ)) / (n : ℝ)
  have hsum_range_lin : ∀ m : ℕ, ∑ i ∈ Finset.range m, (2 * (i : ℝ) + 1 - (m : ℝ)) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hshift :
          ∑ i ∈ Finset.range k, (2 * (i : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) =
            ∑ i ∈ Finset.range k, ((2 * (i : ℝ) + 1 - (k : ℝ)) - 1) := by
        apply Finset.sum_congr rfl; intro i _; push_cast; ring
      rw [hshift, Finset.sum_sub_distrib, ih]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hw_sum : ∑ i : Fin n, w i = 0 := by
    dsimp [w]
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i => 2 * (i : ℝ) + 1 - (n : ℝ)),
      hsum_range_lin n, zero_div]
  have hw_sq : ∑ i : Fin n, (w i) ^ 2 ≤ (n : ℝ) / 3 := by
    have hsum_odd : ∀ m : ℕ,
        ∑ i ∈ Finset.range m, (2 * (i : ℝ) + 1 - (m : ℝ)) ^ 2 = ((m : ℝ) ^ 3 - (m : ℝ)) / 3 := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hshift :
            ∑ i ∈ Finset.range k, (2 * (i : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) ^ 2 =
              ∑ i ∈ Finset.range k, ((2 * (i : ℝ) + 1 - (k : ℝ)) ^ 2 -
                2 * (2 * (i : ℝ) + 1 - (k : ℝ)) + 1) := by
          apply Finset.sum_congr rfl; intro i _; push_cast; ring
        rw [hshift, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ih,
          hsum_range_lin k]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hfin : ∑ i : Fin n, (w i) ^ 2 =
        (∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1 - (n : ℝ)) ^ 2) / (n : ℝ) ^ 2 := by
      dsimp [w]; simp_rw [div_pow, ← Finset.sum_div]; congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i => (2 * (i : ℝ) + 1 - (n : ℝ)) ^ 2)]
    rw [hfin, hsum_odd n, div_le_div_iff₀ (sq_pos_of_pos hnR) (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  have hV_nonneg : 0 ≤ V :=
    div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hnR.le
  have hv_nonneg : 0 ≤ v := div_nonneg hV_nonneg hR2.le
  have hq_sq : (∑ i : Fin n, (q i) ^ 2) / (n : ℝ) = v := by
    have hq_sum : ∑ i : Fin n, (q i) ^ 2 = (∑ i : Fin n, (r i) ^ 2) / R ^ 2 := by
      dsimp [q]; simp_rw [div_pow, ← Finset.sum_div]
    rw [hq_sum]; dsimp [v, V]; ring
  have hv_le1 : v ≤ 1 := by
    rw [← hq_sq, div_le_one hnR]
    calc
      ∑ i : Fin n, (q i) ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => by nlinarith [abs_le.mp (hq i)])
      _ = (n : ℝ) := by simp
  split_ifs with hv13
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w r
    have hG_sq : G ^ 2 ≤ V / 3 := by
      dsimp [G]
      rw [div_pow]
      have hV_eq : ∑ i : Fin n, (r i) ^ 2 = (n : ℝ) * V := by dsimp [V]; field_simp
      rw [hV_eq] at hcs
      have h1 : (∑ i : Fin n, w i * r i) ^ 2 ≤ ((n : ℝ) / 3) * ((n : ℝ) * V) :=
        hcs.trans (mul_le_mul_of_nonneg_right hw_sq (by positivity))
      rw [div_le_iff₀ (sq_pos_of_pos hnR)]; nlinarith
    have hrhs_eq : R * Real.sqrt (v / 3) = Real.sqrt (V / 3) := by
      dsimp [v]
      rw [div_div, mul_comm (R ^ 2) 3, ← div_div,
        Real.sqrt_div (div_nonneg hV_nonneg (by norm_num)), Real.sqrt_sq hR.le]
      field_simp
    rw [hrhs_eq]
    exact Real.le_sqrt_of_sq_le hG_sq
  · have hv13' : (1 : ℝ) / 3 < v := not_le.mp hv13
    by_cases hv1 : v = 1
    · rw [hv1]
      have h1 : (1 : ℝ) / 2 - 3 / 8 * (1 - 1) ^ 2 = 1 / 2 := by ring
      rw [h1]
      have hG_le : G ≤ R * ((∑ i : Fin n, |w i|) / (n : ℝ)) := by
        dsimp [G]
        have hsum_le : ∑ i : Fin n, w i * r i ≤ ∑ i : Fin n, R * |w i| := by
          apply Finset.sum_le_sum; intro i _
          calc w i * r i ≤ |w i * r i| := le_abs_self _
          _ = |w i| * |r i| := abs_mul _ _
          _ ≤ |w i| * R := mul_le_mul_of_nonneg_left (hr i) (abs_nonneg _)
          _ = R * |w i| := mul_comm _ _
        rw [← Finset.mul_sum] at hsum_le
        calc (∑ i : Fin n, w i * r i) / (n : ℝ)
            ≤ (R * ∑ i : Fin n, |w i|) / (n : ℝ) := div_le_div_of_nonneg_right hsum_le hnR.le
          _ = R * ((∑ i : Fin n, |w i|) / (n : ℝ)) := by ring
      have habs_le : (∑ i : Fin n, |w i|) / (n : ℝ) ≤ 1 / 2 := by
        let F0 : ℝ → ℝ := fun s => if 0 ≤ s then s ^ 2 / 2 else -(s ^ 2 / 2)
        have hmid0 : ∀ a b : ℝ, a ≤ b → (b - a) * |(a + b) / 2| ≤ F0 b - F0 a := by
          intro a b hab; dsimp [F0]
          split_ifs with hb ha ha
          · rw [abs_of_nonneg (by linarith)]; nlinarith
          · cases le_total 0 ((a + b) / 2) with
            | inl hp => rw [abs_of_nonneg hp]; nlinarith
            | inr hn' => rw [abs_of_nonpos hn']; nlinarith
          · linarith
          · rw [abs_of_nonpos (by linarith)]; nlinarith
        let pt : ℕ → ℝ := fun k => 2 * (k : ℝ) / (n : ℝ) - 1
        have hsum_t : ∑ i : Fin n, (2 / (n : ℝ)) * |w i| ≤ F0 1 - F0 (-1) := by
          have hstep : ∀ i : Fin n, (2 / (n : ℝ)) * |w i| ≤ F0 (pt (i.val + 1)) - F0 (pt i.val) := by
            intro i
            have hdiff : pt (i.val + 1) - pt i.val = 2 / (n : ℝ) := by
              dsimp [pt]; push_cast; field_simp; ring
            have hab : pt i.val ≤ pt (i.val + 1) := by
              have hpos : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
              linarith
            have hmid : (pt i.val + pt (i.val + 1)) / 2 = w i := by
              dsimp [pt, w]; push_cast; field_simp; ring
            have h := hmid0 (pt i.val) (pt (i.val + 1)) hab
            rwa [hdiff, hmid] at h
          have ht : ∑ i : Fin n, (F0 (pt (i.val + 1)) - F0 (pt i.val)) = F0 (pt n) - F0 (pt 0) := by
            rw [Fin.sum_univ_eq_sum_range (fun k => F0 (pt (k + 1)) - F0 (pt k))]
            exact Finset.sum_range_sub (fun k => F0 (pt k)) n
          have hptn : pt n = 1 := by dsimp [pt]; field_simp; ring
          have hpt0 : pt 0 = -1 := by dsimp [pt]; simp
          calc ∑ i : Fin n, (2 / (n : ℝ)) * |w i|
              ≤ ∑ i : Fin n, (F0 (pt (i.val + 1)) - F0 (pt i.val)) :=
                Finset.sum_le_sum (fun i _ => hstep i)
            _ = F0 1 - F0 (-1) := by rw [ht, hptn, hpt0]
        rw [← Finset.mul_sum] at hsum_t
        have hF0 : F0 1 - F0 (-1) = 1 := by dsimp [F0]; norm_num
        rw [hF0] at hsum_t
        have h2 : (2 / (n : ℝ)) * ∑ i : Fin n, |w i| = 2 * ((∑ i : Fin n, |w i|) / (n : ℝ)) := by ring
        linarith
      exact hG_le.trans (mul_le_mul_of_nonneg_left habs_le hR.le)
    · have hv_lt1 : v < 1 := lt_of_le_of_ne hv_le1 hv1
      set lam : ℝ := 2 / (3 * (1 - v)) with hlam_def
      have hlam_gt1 : 1 < lam := by
        rw [hlam_def, one_lt_div (by linarith : 0 < 3 * (1 - v))]; linarith
      have hlam_pos : 0 < lam := by linarith
      have ht_lt1 : 1 / lam < 1 := (div_lt_one hlam_pos).mpr hlam_gt1
      have hpoint : ∀ i : Fin n, w i * q i - (1 / (2 * lam)) * (q i) ^ 2 ≤ clampedPhi lam (w i) := by
        intro i
        have hqi := abs_le.mp (hq i)
        have h := clampedPhi_ge lam (w i) (q i) hlam_pos hqi.1 hqi.2
        have heq : q i * w i - q i ^ 2 / (2 * lam) = w i * q i - 1 / (2 * lam) * q i ^ 2 := by ring
        linarith
      let pt : ℕ → ℝ := fun k => 2 * (k : ℝ) / (n : ℝ) - 1
      have hsum_φ : ∑ i : Fin n, (2 / (n : ℝ)) * clampedPhi lam (w i) ≤
          clampedF lam 1 - clampedF lam (-1) := by
        have hstep : ∀ i : Fin n, (2 / (n : ℝ)) * clampedPhi lam (w i) ≤
            clampedF lam (pt (i.val + 1)) - clampedF lam (pt i.val) := by
          intro i
          have hdiff : pt (i.val + 1) - pt i.val = 2 / (n : ℝ) := by
            dsimp [pt]; push_cast; field_simp; ring
          have hab : pt i.val ≤ pt (i.val + 1) := by
            have hpos : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
            linarith
          have hmid : (pt i.val + pt (i.val + 1)) / 2 = w i := by
            dsimp [pt, w]; push_cast; field_simp; ring
          have h := clamped_midpoint_ineq lam (pt i.val) (pt (i.val + 1)) hlam_pos hab
          rwa [hdiff, hmid] at h
        have ht : ∑ i : Fin n, (clampedF lam (pt (i.val + 1)) - clampedF lam (pt i.val)) =
            clampedF lam (pt n) - clampedF lam (pt 0) := by
          rw [Fin.sum_univ_eq_sum_range (fun k => clampedF lam (pt (k + 1)) - clampedF lam (pt k))]
          exact Finset.sum_range_sub (fun k => clampedF lam (pt k)) n
        have hptn : pt n = 1 := by dsimp [pt]; field_simp; ring
        have hpt0 : pt 0 = -1 := by dsimp [pt]; simp
        calc ∑ i : Fin n, (2 / (n : ℝ)) * clampedPhi lam (w i)
            ≤ ∑ i : Fin n, (clampedF lam (pt (i.val + 1)) - clampedF lam (pt i.val)) :=
              Finset.sum_le_sum (fun i _ => hstep i)
          _ = clampedF lam 1 - clampedF lam (-1) := by rw [ht, hptn, hpt0]
      have hF_val : clampedF lam 1 - clampedF lam (-1) = 1 - (1 / lam) + (1 / lam) ^ 2 / 3 := by
        rw [clampedF_right lam 1 hlam_pos ht_lt1.le, clampedF_left lam (-1) hlam_pos (by linarith)]
        ring
      rw [hF_val, ← Finset.mul_sum] at hsum_φ
      have havg_φ : (∑ i : Fin n, clampedPhi lam (w i)) / (n : ℝ) ≤
          1 / 2 - (1 / lam) / 2 + (1 / lam) ^ 2 / 6 := by
        have h2 : (2 / (n : ℝ)) * ∑ i : Fin n, clampedPhi lam (w i) =
            2 * ((∑ i : Fin n, clampedPhi lam (w i)) / (n : ℝ)) := by ring
        linarith
      have hG_div_R : G / R = (∑ i : Fin n, w i * q i) / (n : ℝ) := by
        dsimp [G, q]
        have h1 : ∀ i : Fin n, w i * (r i / R) = (w i * r i) / R := by intro i; ring
        simp_rw [h1, ← Finset.sum_div]
        dsimp [w]; ring
      have hsum_pt : (∑ i : Fin n, w i * q i) / (n : ℝ) -
          (1 / (2 * lam)) * ((∑ i : Fin n, (q i) ^ 2) / (n : ℝ)) ≤
          (∑ i : Fin n, clampedPhi lam (w i)) / (n : ℝ) := by
        have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
        have hdiv := div_le_div_of_nonneg_right hs hnR.le
        have hring : (∑ i : Fin n, w i * q i - 1 / (2 * lam) * ∑ i : Fin n, (q i) ^ 2) / (n : ℝ) =
            (∑ i : Fin n, w i * q i) / (n : ℝ) - (1 / (2 * lam)) * ((∑ i : Fin n, (q i) ^ 2) / (n : ℝ)) := by
          ring
        linarith
      have hG_norm : G / R ≤ 1 / 2 - 3 / 8 * (1 - v) ^ 2 := by
        rw [hq_sq] at hsum_pt
        have h2 : G / R ≤ 1 / 2 - (1 / lam) / 2 + (1 / lam) ^ 2 / 6 + (1 / (2 * lam)) * v := by
          rw [hG_div_R]
          have h3' := le_trans hsum_pt havg_φ
          linarith
        have h3 : 1 / 2 - (1 / lam) / 2 + (1 / lam) ^ 2 / 6 + (1 / (2 * lam)) * v =
            1 / 2 - 3 / 8 * (1 - v) ^ 2 := by
          rw [hlam_def]; field_simp; ring
        linarith
      have hG_final := (div_le_iff₀ hR).mp hG_norm
      linarith


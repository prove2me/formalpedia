-- Prove2me | solution 1 for BOLDSelect.Balance.bold_window_length_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:10:27.862975+00:00
-- url     : https://prove2.me/submissions/263d2baa-ca0c-4e44-80f2-9d8e33995968

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum
import Theorems.hex_9d.hex_3b.Thm_BOLDSelect_Balance_starvation_window_algebra
import Theorems.hex_6f.hex_c8.Thm_BOLDSelect_Balance_bold_window_comparison_gaussian

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma w3_cnt_succ {M : ℕ} (xs : ℕ → Fin M) (t : ℕ) (z : Fin M) :
    sampleCount xs (t + 1) z = sampleCount xs t z + if xs t = z then 1 else 0 := by
  unfold sampleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma w3_mono {M : ℕ} (xs : ℕ → Fin M) (x : Fin M) {t t' : ℕ} (h : t ≤ t') :
    sampleCount xs t x ≤ sampleCount xs t' x := by
  unfold sampleCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

lemma w3_const {M : ℕ} (xs : ℕ → Fin M) (x : Fin M) (t : ℕ) :
    ∀ n, (∀ m, t ≤ m → m < t + n → xs m ≠ x) → sampleCount xs (t + n) x = sampleCount xs t x := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [← add_assoc, w3_cnt_succ, if_neg (h _ (by omega) (by omega)), add_zero]
    exact ih (fun m h1 h2 => h m h1 (by omega))

lemma w3_last {M : ℕ} (xs : ℕ → Fin M) (x : Fin M) (t : ℕ) :
    ∀ n, sampleCount xs t x < sampleCount xs (t + n) x →
      ∃ m, t ≤ m ∧ m < t + n ∧ xs m = x ∧ ∀ m', m < m' → m' < t + n → xs m' ≠ x := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (lt_irrefl _)
  | succ n ih =>
    intro h
    by_cases hx : xs (t + n) = x
    · exact ⟨t + n, by omega, by omega, hx, fun m' h1 h2 => by omega⟩
    · rw [← add_assoc, w3_cnt_succ, if_neg hx, add_zero] at h
      obtain ⟨m, h1, h2, h3, h4⟩ := ih h
      refine ⟨m, h1, by omega, h3, fun m' h5 h6 => ?_⟩
      by_cases he : m' = t + n
      · rw [he]; exact hx
      · exact h4 m' h5 (by omega)

lemma w3_conv (sy sb sz N0y Nty N0b Ntb N0z lst lz t0 ρ0 ρt ρp R η uy kst : ℝ)
    (hsy : 0 < sy) (hsb : 0 < sb) (hsz : 0 < sz) (hlst : 0 < lst) (hlz : 0 < lz) (ht0 : 1 ≤ t0)
    (hb1 : lst * t0 ≤ N0b) (hb2 : N0b ≤ Ntb) (hb3 : Ntb ≤ N0b + kst)
    (hz1 : lz * t0 ≤ N0z) (hy1 : 0 < N0y) (hy2 : N0y ≤ Nty) (hy3 : Nty ≤ uy * t0)
    (hρ1 : ρ0 - 1 ≤ ρp) (hρp : 0 ≤ ρp) (hρ0 : 0 ≤ ρ0) (hρR : ρ0 ≤ R) (hη : |ρ0 - ρt| ≤ η)
    (hcmp : sy / N0y - sy / Nty ≤ (ρ0 - 1) * (sb / N0b - sb / Ntb) +
      ρ0 * (sz / N0z - sz / (N0z + 1)) + (ρ0 - ρt) * (sb / Ntb + sz / (N0z + 1))) :
    Nty + 1 - N0y ≤ 1 + uy ^ 2 / sy *
      (ρp * sb * kst / lst ^ 2 + R * sz / lz ^ 2 + η * t0 * (sb / lst + sz / lz)) := by
  have ht0p : 0 < t0 := by linarith
  have hL : 0 < lst * t0 := by positivity
  have hLz : 0 < lz * t0 := by positivity
  have hN0b : 0 < N0b := by linarith
  have hNtb : 0 < Ntb := by linarith
  have hN0z : 0 < N0z := by linarith
  have hNty : 0 < Nty := by linarith
  have hkst : 0 ≤ Ntb - N0b := by linarith
  have hη0 : 0 ≤ η := le_trans (abs_nonneg _) hη
  -- T1
  have hΔb0 : 0 ≤ sb / N0b - sb / Ntb := by
    rw [sub_nonneg]; exact div_le_div_of_nonneg_left hsb.le hN0b hb2
  have hΔb : sb / N0b - sb / Ntb ≤ sb * kst / (lst * t0) ^ 2 := by
    have e : sb / N0b - sb / Ntb = sb * (Ntb - N0b) / (N0b * Ntb) := by field_simp
    rw [e]
    have h1 : sb * (Ntb - N0b) ≤ sb * kst := mul_le_mul_of_nonneg_left (by linarith) hsb.le
    have h2 : (lst * t0) ^ 2 ≤ N0b * Ntb := by nlinarith
    calc sb * (Ntb - N0b) / (N0b * Ntb) ≤ sb * kst / (N0b * Ntb) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ sb * kst / (lst * t0) ^ 2 := by
          apply div_le_div_of_nonneg_left _ (by positivity) h2
          have : 0 ≤ kst := by linarith
          positivity
  have hT1 : (ρ0 - 1) * (sb / N0b - sb / Ntb) ≤ ρp * (sb * kst / (lst * t0) ^ 2) := by
    calc (ρ0 - 1) * (sb / N0b - sb / Ntb) ≤ ρp * (sb / N0b - sb / Ntb) :=
          mul_le_mul_of_nonneg_right hρ1 hΔb0
      _ ≤ ρp * (sb * kst / (lst * t0) ^ 2) := mul_le_mul_of_nonneg_left hΔb hρp
  -- T2
  have hT2 : ρ0 * (sz / N0z - sz / (N0z + 1)) ≤ R * (sz / (lz * t0) ^ 2) := by
    have e : sz / N0z - sz / (N0z + 1) = sz / (N0z * (N0z + 1)) := by field_simp; ring
    rw [e]
    have h1 : sz / (N0z * (N0z + 1)) ≤ sz / (lz * t0) ^ 2 := by
      apply div_le_div_of_nonneg_left hsz.le (by positivity)
      nlinarith
    have h0 : 0 ≤ sz / (N0z * (N0z + 1)) := by positivity
    calc ρ0 * (sz / (N0z * (N0z + 1))) ≤ R * (sz / (N0z * (N0z + 1))) :=
          mul_le_mul_of_nonneg_right hρR h0
      _ ≤ R * (sz / (lz * t0) ^ 2) := mul_le_mul_of_nonneg_left h1 (hρ0.trans hρR)
  -- T3
  have hT3 : (ρ0 - ρt) * (sb / Ntb + sz / (N0z + 1)) ≤ η * (sb / (lst * t0) + sz / (lz * t0)) := by
    have hA0 : 0 ≤ sb / Ntb + sz / (N0z + 1) := by positivity
    have hA : sb / Ntb + sz / (N0z + 1) ≤ sb / (lst * t0) + sz / (lz * t0) := by
      have := div_le_div_of_nonneg_left hsb.le hL (hb1.trans hb2)
      have := div_le_div_of_nonneg_left hsz.le hLz (show lz * t0 ≤ N0z + 1 by linarith)
      linarith
    calc (ρ0 - ρt) * (sb / Ntb + sz / (N0z + 1)) ≤ |ρ0 - ρt| * (sb / Ntb + sz / (N0z + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hA0
      _ ≤ η * (sb / (lst * t0) + sz / (lz * t0)) := mul_le_mul hη hA hA0 hη0
  set X := ρp * (sb * kst / (lst * t0) ^ 2) + R * (sz / (lz * t0) ^ 2) +
    η * (sb / (lst * t0) + sz / (lz * t0)) with hX
  have hX0 : 0 ≤ X := by
    have : 0 ≤ kst := by linarith
    have : 0 ≤ R := hρ0.trans hρR
    positivity
  have hLHS : sy / N0y - sy / Nty ≤ X := by linarith
  have e : sy / N0y - sy / Nty = sy * (Nty - N0y) / (N0y * Nty) := by field_simp
  rw [e, div_le_iff₀ (by positivity)] at hLHS
  have h4 : Nty - N0y ≤ N0y * Nty / sy * X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsy]; linarith
  have h5 : N0y * Nty / sy * X ≤ (uy * t0) ^ 2 / sy * X := by
    apply mul_le_mul_of_nonneg_right _ hX0
    apply div_le_div_of_nonneg_right _ hsy.le
    have : 0 ≤ uy * t0 := by linarith
    nlinarith
  have e2 : (uy * t0) ^ 2 / sy * X = uy ^ 2 / sy *
      (ρp * sb * kst / lst ^ 2 + R * sz / lz ^ 2 + η * t0 * (sb / lst + sz / lz)) := by
    rw [hX]; field_simp
  linarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (hX : IsBOLD Fam θ0 w xs)
    (b z : Fin M) (hzb : z ≠ b) (lst lz uz β κ R : ℝ) (u : Fin M → ℝ)
    (hlst : 0 < lst) (hlz : 0 < lz) (huz : 0 ≤ uz) (hβ : 0 ≤ β) (hκ : 0 < κ) (hR : 0 ≤ R)
    (hu : ∀ y, 0 ≤ u y) :
    ∃ G0 G1 : ℝ, ∀ (t0 t1 : ℕ) (η : ℝ) (ρp : Fin M → ℝ), 1 ≤ t0 → t0 < t1 → 0 ≤ η →
      (∀ t, t0 ≤ t → t ≤ t1 →
        argmaxSet (sampleMean θ0 w xs t) = {b} ∧ ∀ x, 0 < sampleCount xs t x) →
      xs t0 = z → (∀ t, t0 < t → t < t1 → xs t ≠ z) →
      lst * t0 ≤ sampleCount xs t0 b → lz * t0 ≤ sampleCount xs t0 z →
      (sampleCount xs t0 z : ℝ) ≤ uz * t0 →
      (∀ y ∈ (Finset.univ.erase b).erase z,
        (sampleCount xs t1 y : ℝ) ≤ u y * t0 ∧ 0 ≤ ρp y ∧ ρp y ≤ R ∧
        (sampleMean θ0 w xs t0 y - sampleMean θ0 w xs t0 b) ^ 2 /
          (sampleMean θ0 w xs t0 z - sampleMean θ0 w xs t0 b) ^ 2 ≤ 1 + ρp y ∧
        (sampleMean θ0 w xs t0 y - sampleMean θ0 w xs t0 b) ^ 2 /
          (sampleMean θ0 w xs t0 z - sampleMean θ0 w xs t0 b) ^ 2 ≤ R ∧
        ∀ t, t0 < t → t < t1 →
          |(sampleMean θ0 w xs t0 y - sampleMean θ0 w xs t0 b) ^ 2 /
              (sampleMean θ0 w xs t0 z - sampleMean θ0 w xs t0 b) ^ 2 -
            (sampleMean θ0 w xs t y - sampleMean θ0 w xs t b) ^ 2 /
              (sampleMean θ0 w xs t z - sampleMean θ0 w xs t b) ^ 2| ≤ η) →
      |∑ x ∈ Finset.univ.erase b, (sampleCount xs t0 x : ℝ) ^ 2 / s x -
          (sampleCount xs t0 b : ℝ) ^ 2 / s b| ≤ β * t0 →
      |∑ x ∈ Finset.univ.erase b, (sampleCount xs t1 x : ℝ) ^ 2 / s x -
          (sampleCount xs t1 b : ℝ) ^ 2 / s b| ≤ β * t0 →
      (s b : ℝ) ^ 2 / lst ^ 3 *
          ∑ y ∈ (Finset.univ.erase b).erase z, u y ^ 3 * ρp y / (s y : ℝ) ^ 2 ≤ 1 - κ →
      (t1 : ℝ) - t0 ≤ G0 + G1 * η * t0 := by
  classical
  have hsp : ∀ x, (0 : ℝ) < s x := fun x =>
    lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))
  set Y := (Finset.univ.erase b).erase z with hYdef
  obtain ⟨G0, G1, hG⟩ := starvation_window_algebra Y (s b : ℝ) lst lz (s z : ℝ) uz β κ R
    (fun x => (s x : ℝ)) u (hsp b) hlst hlz (hsp z) (fun y _ => hsp y) (fun y _ => hu y) hκ hR hβ huz
  refine ⟨G0, G1, ?_⟩
  intro t0 t1 η ρp ht0 ht01 hη hlead hz0 hzno hb0 hz1 hz2 hY hE0 hE1 hmarg
  have ht0r : (1 : ℝ) ≤ t0 := by exact_mod_cast ht0
  -- counts of z inside the window
  have hzcnt : ∀ t, t0 < t → t ≤ t1 → sampleCount xs t z = sampleCount xs t0 z + 1 := by
    intro t h1 h2
    have e1 : sampleCount xs (t0 + 1) z = sampleCount xs t0 z + 1 := by
      rw [w3_cnt_succ, if_pos hz0]
    obtain ⟨n, rfl⟩ : ∃ n, t = t0 + 1 + n := ⟨t - (t0 + 1), by omega⟩
    rw [w3_const xs z (t0 + 1) n (fun m h3 h4 => hzno m (by omega) (by omega)), e1]
  set N0 : Fin M → ℝ := fun x => (sampleCount xs t0 x : ℝ) with hN0
  set N1 : Fin M → ℝ := fun x => (sampleCount xs t1 x : ℝ) with hN1
  set kst : ℝ := N1 b - N0 b with hkst
  set k : Fin M → ℝ := fun y => N1 y - N0 y with hk
  have hmonoR : ∀ x, N0 x ≤ N1 x := fun x => by
    simp only [hN0, hN1]; exact_mod_cast w3_mono xs x ht01.le
  have hkst0 : 0 ≤ kst := by simp only [hkst]; linarith [hmonoR b]
  have hzR : N1 z = N0 z + 1 := by
    simp only [hN0, hN1]; rw [hzcnt t1 ht01 le_rfl]; push_cast; ring
  have hbY : b ∉ Y := by simp [hYdef]
  have hzmem : z ∈ Finset.univ.erase b := Finset.mem_erase.2 ⟨hzb, Finset.mem_univ _⟩
  -- total count
  have htot : ∀ (F : Fin M → ℝ), ∑ x, F x = F b + F z + ∑ y ∈ Y, F y := by
    intro F
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← Finset.add_sum_erase _ _ hzmem, add_assoc]
  have hlen : (t1 : ℝ) - t0 = kst + ∑ y ∈ Y, k y + 1 := by
    have h1 : (t1 : ℝ) = ∑ x, N1 x := by
      simp only [hN1]; exact_mod_cast (sampleCount_sum xs t1).symm
    have h0 : (t0 : ℝ) = ∑ x, N0 x := by
      simp only [hN0]; exact_mod_cast (sampleCount_sum xs t0).symm
    rw [h1, h0, htot N1, htot N0, hzR]
    simp only [hkst, hk, Finset.sum_sub_distrib]
    ring
  -- hypothesis 1
  have hyp1 : ∀ y ∈ Y, k y ≤ 1 + u y ^ 2 / (s y : ℝ) *
      (ρp y * s b * kst / lst ^ 2 + R * s z / lz ^ 2 + η * t0 * (s b / lst + s z / lz)) := by
    intro y hy
    have hyz : y ≠ z := Finset.ne_of_mem_erase hy
    have hyb : y ≠ b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
    obtain ⟨hu1, hρp0, hρpR, hρ1, hρR, hρη⟩ := hY y hy
    by_cases hlt : sampleCount xs t0 y < sampleCount xs t1 y
    · obtain ⟨n, hn⟩ : ∃ n, t1 = t0 + n := ⟨t1 - t0, by omega⟩
      rw [hn] at hlt
      obtain ⟨ty, h1, h2, h3, h4⟩ := w3_last xs y t0 n hlt
      rw [← hn] at h2 h4
      have hty0 : t0 < ty := by
        rcases eq_or_lt_of_le h1 with h | h
        · subst h; exact absurd (hz0.symm.trans h3) (Ne.symm hyz)
        · exact h
      have hNty : sampleCount xs t1 y = sampleCount xs ty y + 1 := by
        obtain ⟨m, hm⟩ : ∃ m, t1 = ty + 1 + m := ⟨t1 - (ty + 1), by omega⟩
        rw [hm, w3_const xs y (ty + 1) m (fun m' h5 h6 => h4 m' (by omega) (by omega)),
          w3_cnt_succ, if_pos h3]
      have hNtz := hzcnt ty hty0 h2.le
      have cmp := bold_window_comparison_gaussian Fam s hs hFam θ0 w xs hX b y z hyb hzb t0 ty
        (hlead t0 le_rfl ht01.le).1 (hlead ty h1 h2.le).1 (hlead t0 le_rfl ht01.le).2
        (hlead ty h1 h2.le).2 hz0 h3
      rw [hNtz] at cmp
      push_cast at cmp
      have hρ0 : 0 ≤ (sampleMean θ0 w xs t0 y - sampleMean θ0 w xs t0 b) ^ 2 /
          (sampleMean θ0 w xs t0 z - sampleMean θ0 w xs t0 b) ^ 2 := by positivity
      have hmb1 : (sampleCount xs t0 b : ℝ) ≤ sampleCount xs ty b := by
        exact_mod_cast w3_mono xs b h1
      have hmb2 : (sampleCount xs ty b : ℝ) ≤ sampleCount xs t1 b := by
        exact_mod_cast w3_mono xs b h2.le
      have hmy1 : (sampleCount xs t0 y : ℝ) ≤ sampleCount xs ty y := by
        exact_mod_cast w3_mono xs y h1
      have hmy2 : (sampleCount xs t1 y : ℝ) = sampleCount xs ty y + 1 := by
        rw [hNty]; push_cast; ring
      have hpos : (0 : ℝ) < sampleCount xs t0 y := by exact_mod_cast (hlead t0 le_rfl ht01.le).2 y
      have := w3_conv (s y) (s b) (s z) (sampleCount xs t0 y) (sampleCount xs ty y)
        (sampleCount xs t0 b) (sampleCount xs ty b) (sampleCount xs t0 z) lst lz t0 _ _ (ρp y) R η
        (u y) kst (hsp y) (hsp b) (hsp z) hlst hlz ht0r hb0 hmb1 (by simp only [hkst, hN0, hN1]; linarith)
        hz1 hpos hmy1 (by linarith) (by linarith) hρp0 hρ0 hρR (hρη ty hty0 h2) cmp
      simp only [hk, hN0, hN1]
      rw [hmy2]
      linarith
    · have he : N1 y = N0 y := le_antisymm (by simp only [hN0, hN1]; exact_mod_cast not_lt.1 hlt)
        (hmonoR y)
      have : k y = 0 := by simp only [hk]; rw [he]; ring
      rw [this]
      have := hsp y; have := hsp b; have := hsp z; have := hu y
      have : (0 : ℝ) ≤ t0 := by linarith
      positivity
  -- hypothesis 2 (total balance band)
  have hyp2 : kst ≤ s b / lst * ∑ y ∈ Y, u y * k y / s y + s b * (2 * uz + 1) / (2 * lst * s z) +
      s b * β / lst := by
    have hS : ∀ (F : Fin M → ℝ), ∑ x ∈ Finset.univ.erase b, F x ^ 2 / s x =
        F z ^ 2 / s z + ∑ y ∈ Y, F y ^ 2 / s y := by
      intro F; rw [← Finset.add_sum_erase _ _ hzmem]
    have hE0' := hS N0
    have hE1' := hS N1
    simp only [hN0, hN1] at hE0' hE1'
    rw [hE0'] at hE0
    rw [hE1'] at hE1
    have a0 := (abs_le.1 hE0).2
    have a1 := (abs_le.1 hE1).1
    have hsumY : ∑ y ∈ Y, ((N1 y) ^ 2 / s y - (N0 y) ^ 2 / s y) ≤
        2 * t0 * ∑ y ∈ Y, u y * k y / s y := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun y hy => ?_)
      have hu1 := (hY y hy).1
      have hm := hmonoR y
      have hn0 : (0 : ℝ) ≤ N0 y := by simp only [hN0]; positivity
      have e : (N1 y) ^ 2 / s y - (N0 y) ^ 2 / s y = (N1 y - N0 y) * (N1 y + N0 y) / s y := by ring
      rw [e, show 2 * (t0 : ℝ) * (u y * k y / s y) = (N1 y - N0 y) * (2 * u y * t0) / s y by
        simp only [hk]; ring]
      apply div_le_div_of_nonneg_right _ (hsp y).le
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      simp only [hN1] at hu1 ⊢
      linarith
    have hb2 : kst * (2 * lst * t0) ≤ N1 b ^ 2 - N0 b ^ 2 := by
      have : N1 b ^ 2 - N0 b ^ 2 = kst * (N1 b + N0 b) := by simp only [hkst]; ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ hkst0
      have := hmonoR b
      simp only [hN0] at this hb0 ⊢
      linarith
    have hS1 : N1 b ^ 2 - N0 b ^ 2 ≤ s b * (∑ y ∈ Y, ((N1 y) ^ 2 / s y - (N0 y) ^ 2 / s y) +
        (2 * N0 z + 1) / s z + 2 * β * t0) := by
      have e : (N1 z) ^ 2 / s z - (N0 z) ^ 2 / s z = (2 * N0 z + 1) / s z := by rw [hzR]; ring
      rw [Finset.sum_sub_distrib]
      have h3 : N1 b ^ 2 / s b - N0 b ^ 2 / s b ≤ (N1 z ^ 2 / s z + ∑ y ∈ Y, N1 y ^ 2 / s y) -
          (N0 z ^ 2 / s z + ∑ y ∈ Y, N0 y ^ 2 / s y) + 2 * β * t0 := by
        simp only [hN0, hN1] at a0 a1 ⊢; linarith
      have e2 : N1 b ^ 2 / s b - N0 b ^ 2 / s b = (N1 b ^ 2 - N0 b ^ 2) / s b := by ring
      rw [e2, div_le_iff₀ (hsp b)] at h3
      nlinarith [hsp b]
    have hz3 : (2 * N0 z + 1) / s z ≤ (2 * uz * t0 + 1) / s z := by
      apply div_le_div_of_nonneg_right _ (hsp z).le
      simp only [hN0]; linarith
    have key : kst * (2 * lst * t0) ≤ s b * (2 * t0 * ∑ y ∈ Y, u y * k y / s y +
        (2 * uz * t0 + 1) / s z + 2 * β * t0) := by
      have := mul_le_mul_of_nonneg_left (show ∑ y ∈ Y, ((N1 y) ^ 2 / s y - (N0 y) ^ 2 / s y) +
        (2 * N0 z + 1) / s z + 2 * β * t0 ≤ 2 * t0 * ∑ y ∈ Y, u y * k y / s y +
        (2 * uz * t0 + 1) / s z + 2 * β * t0 by linarith) (hsp b).le
      linarith
    have hpos : 0 < 2 * lst * t0 := by positivity
    have h5 := (le_div_iff₀ hpos).2 key
    have e6 : s b * (2 * t0 * ∑ y ∈ Y, u y * k y / s y + (2 * uz * t0 + 1) / s z + 2 * β * t0) /
        (2 * lst * t0) = s b / lst * ∑ y ∈ Y, u y * k y / s y +
        s b * (2 * uz * t0 + 1) / (2 * lst * t0 * s z) + s b * β / lst := by
      have := hsp z; have := hsp b
      field_simp
    have h6 : s b * (2 * uz * t0 + 1) / (2 * lst * t0 * s z) ≤ s b * (2 * uz + 1) / (2 * lst * s z) := by
      have := hsp z; have := hsp b
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h7 : (0 : ℝ) ≤ s b * (2 * lst * s z) := by positivity
      have h8 : (0 : ℝ) ≤ (t0 : ℝ) - 1 := by linarith
      have e7 : (s b : ℝ) * (2 * uz + 1) * (2 * lst * t0 * s z) -
          s b * (2 * uz * t0 + 1) * (2 * lst * s z) = s b * (2 * lst * s z) * ((t0 : ℝ) - 1) := by ring
      have := mul_nonneg h7 h8
      linarith
    rw [e6] at h5
    refine h5.trans ?_
    exact add_le_add (add_le_add le_rfl h6) le_rfl
  have := hG t0 kst η k ρp ht0r hη hkst0 (fun y hy => ⟨(hY y hy).2.1, (hY y hy).2.2.1⟩) hyp1 hyp2 hmarg
  rw [hlen]
  linarith



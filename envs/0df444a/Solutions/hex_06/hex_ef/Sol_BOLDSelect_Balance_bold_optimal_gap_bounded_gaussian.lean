-- Prove2me | solution 1 for BOLDSelect.Balance.bold_optimal_gap_bounded_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:31:22.989144+00:00
-- url     : https://prove2.me/submissions/0579f439-edb2-4da8-bd42-c4122f7f0d80

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_2a.hex_d2.Thm_BOLDSelect_Balance_balanceSum_gaussian_gt_one_iff

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma l5_cnt_succ {M : ℕ} (xs : ℕ → Fin M) (t : ℕ) (z : Fin M) :
    sampleCount xs (t + 1) z = sampleCount xs t z + if xs t = z then 1 else 0 := by
  unfold sampleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma l5_S_succ {M : ℕ} (xs : ℕ → Fin M) (t : ℕ) (b : Fin M) (s : Fin M → ℝ) (hb : xs t ≠ b) :
    ∑ x ∈ Finset.univ.erase b, (sampleCount xs (t + 1) x : ℝ) ^ 2 / s x =
      ∑ x ∈ Finset.univ.erase b, (sampleCount xs t x : ℝ) ^ 2 / s x +
        (2 * (sampleCount xs t (xs t) : ℝ) + 1) / s (xs t) := by
  have h : ∀ x, (sampleCount xs (t + 1) x : ℝ) ^ 2 / s x =
      (sampleCount xs t x : ℝ) ^ 2 / s x +
        if xs t = x then (2 * (sampleCount xs t (xs t) : ℝ) + 1) / s (xs t) else 0 := by
    intro x
    rw [l5_cnt_succ]
    split_ifs with hx
    · subst hx; push_cast; ring
    · simp
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_add_distrib, Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩)]

lemma l5_S_same {M : ℕ} (xs : ℕ → Fin M) (t : ℕ) (b : Fin M) (s : Fin M → ℝ) (hb : xs t = b) :
    ∑ x ∈ Finset.univ.erase b, (sampleCount xs (t + 1) x : ℝ) ^ 2 / s x =
      ∑ x ∈ Finset.univ.erase b, (sampleCount xs t x : ℝ) ^ 2 / s x := by
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [l5_cnt_succ, if_neg (by rw [hb]; exact (Finset.ne_of_mem_erase hx).symm)]
  simp

lemma l5_argmax_ne {M : ℕ} (θ : Fin M → ℝ) (b : Fin M) (hb : argmaxSet θ = {b}) :
    ∀ x, x ≠ b → θ x ≠ θ b := by
  intro x hx he
  have hbm : b ∈ argmaxSet θ := by rw [hb]; exact Finset.mem_singleton_self _
  have hxm : x ∈ argmaxSet θ := by
    unfold argmaxSet at hbm ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbm ⊢
    intro z; rw [he]; exact hbm z
  rw [hb, Finset.mem_singleton] at hxm
  exact hx hxm

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (hX : IsBOLD Fam θ0 w xs)
    (b : Fin M) (c : ℝ) (hc : 0 < c) (n0 : ℕ) (hn0 : 1 ≤ n0)
    (hcond : ∀ t, n0 ≤ t → argmaxSet (sampleMean θ0 w xs t) = {b} ∧
      ∀ x, c * t ≤ sampleCount xs t x) :
    ∃ G : ℕ, ∀ t0, n0 ≤ t0 → xs t0 = b → ∃ t, t0 < t ∧ t ≤ t0 + G ∧ xs t = b := by
  classical
  have hsp : ∀ x, (0 : ℝ) < s x := fun x =>
    lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))
  set smax : ℝ := ∑ x, (s x : ℝ) with hsmax
  have hsle : ∀ x, (s x : ℝ) ≤ smax := fun x =>
    Finset.single_le_sum (f := fun x => (s x : ℝ)) (fun x _ => (hsp x).le) (Finset.mem_univ x)
  have hsmax0 : 0 < smax := lt_of_lt_of_le (hsp b) (hsle b)
  refine ⟨⌈2 * smax / (c * s b)⌉₊ + 1, ?_⟩
  intro t0 ht0 hxb
  by_contra hno
  push Not at hno
  set G := ⌈2 * smax / (c * s b)⌉₊ + 1 with hG
  set S : ℕ → ℝ := fun t => ∑ x ∈ Finset.univ.erase b, (sampleCount xs t x : ℝ) ^ 2 / s x with hSdef
  have hNpos : ∀ t, n0 ≤ t → ∀ x, 0 < sampleCount xs t x := by
    intro t ht x
    have h1 := (hcond t ht).2 x
    have : (0 : ℝ) < c * t := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast hn0.trans ht
      positivity
    exact_mod_cast lt_of_lt_of_le this h1
  -- the balance inequality at a time `t ≥ n0`
  have hbal : ∀ t, n0 ≤ t → (1 < balanceSum Fam (sampleCount xs t) (sampleMean θ0 w xs t) b ↔
      (sampleCount xs t b : ℝ) ^ 2 / s b < S t) := by
    intro t ht
    exact balanceSum_gaussian_gt_one_iff Fam s hs hFam _ _ b (hNpos t ht)
      (l5_argmax_ne _ b (hcond t ht).1)
  -- at `t0`, BOLD chose `b`, so (12) holds
  have h0 : (sampleCount xs t0 b : ℝ) ^ 2 / s b < S t0 := by
    rw [← hbal t0 ht0]
    by_contra h
    exact ((hX t0).2 b (hcond t0 ht0).1).2 h |>.1 hxb
  set B : ℝ := (sampleCount xs t0 b : ℝ) with hB
  set δ : ℝ := 2 * c * t0 / smax with hδ
  -- along the window, the count of `b` is frozen and `S` grows by at least `δ` per step
  have hind : ∀ k, k + 1 ≤ G → (sampleCount xs (t0 + 1 + k) b : ℝ) = B + 1 ∧
      S t0 + k * δ ≤ S (t0 + 1 + k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [show t0 + 1 + 0 = t0 + 1 by ring, l5_cnt_succ, if_pos hxb]; push_cast; ring
      · simp only [CharP.cast_eq_zero, zero_mul, add_zero, hSdef]
        rw [show t0 + 1 + 0 = t0 + 1 by ring, l5_S_same xs t0 b _ hxb]
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have ht : xs (t0 + 1 + k) ≠ b := hno _ (by omega) (by omega)
      have hge : n0 ≤ t0 + 1 + k := by omega
      refine ⟨?_, ?_⟩
      · rw [show t0 + 1 + (k + 1) = (t0 + 1 + k) + 1 by ring, l5_cnt_succ, if_neg ht]
        push_cast; rw [ih1]; ring
      · have hstep := l5_S_succ xs (t0 + 1 + k) b (fun x => (s x : ℝ)) ht
        have hx := (hcond (t0 + 1 + k) hge).2 (xs (t0 + 1 + k))
        have hinc : δ ≤ (2 * (sampleCount xs (t0 + 1 + k) (xs (t0 + 1 + k)) : ℝ) + 1) /
            s (xs (t0 + 1 + k)) := by
          rw [hδ, div_le_div_iff₀ hsmax0 (hsp _)]
          have h1 : (c * t0 : ℝ) ≤ c * ((t0 + 1 + k : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ hc.le; exact_mod_cast (by omega : t0 ≤ t0 + 1 + k)
          have h2 : 0 ≤ c * (t0 : ℝ) := by positivity
          have h3 := hsle (xs (t0 + 1 + k))
          have h4 : (0 : ℝ) ≤ sampleCount xs (t0 + 1 + k) (xs (t0 + 1 + k)) := Nat.cast_nonneg _
          nlinarith
        rw [show t0 + 1 + (k + 1) = (t0 + 1 + k) + 1 by ring]
        simp only [hSdef] at ih2 ⊢
        rw [hstep]; push_cast; linarith
  obtain ⟨h1, h2⟩ := hind (G - 1) (by omega)
  have hG1 : t0 + 1 + (G - 1) = t0 + G := by omega
  rw [hG1] at h1 h2
  -- at `t0 + G`, BOLD did not choose `b`, so (12) fails
  have hnot : ¬ (sampleCount xs (t0 + G) b : ℝ) ^ 2 / s b < S (t0 + G) := by
    rw [← hbal (t0 + G) (by omega)]
    intro h
    exact hno (t0 + G) (by omega) le_rfl (((hX (t0 + G)).2 b (hcond (t0 + G) (by omega)).1).1 h)
  push Not at hnot
  rw [h1] at hnot
  have hGc : 2 * smax / (c * s b) ≤ ((G - 1 : ℕ) : ℝ) := by
    rw [show G - 1 = ⌈2 * smax / (c * s b)⌉₊ by omega]; exact Nat.le_ceil _
  have hsb := hsp b
  have hBle : B ≤ t0 := by rw [hB]; exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have ht01 : (1 : ℝ) ≤ t0 := by exact_mod_cast hn0.trans ht0
  have hGδ : 4 * (t0 : ℝ) / s b ≤ ((G - 1 : ℕ) : ℝ) * δ := by
    calc 4 * (t0 : ℝ) / s b = 2 * smax / (c * s b) * (2 * c * t0 / smax) := by
          field_simp; ring
      _ ≤ ((G - 1 : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_right hGc (by positivity)
  have e0 : B ^ 2 < s b * S t0 := by
    have := (div_lt_iff₀ hsb).1 h0; linarith
  have e1 : s b * S (t0 + G) ≤ (B + 1) ^ 2 := by
    have := (le_div_iff₀ hsb).1 hnot; linarith
  have e2 : s b * (S t0 + 4 * (t0 : ℝ) / s b) ≤ s b * S (t0 + G) :=
    mul_le_mul_of_nonneg_left (by linarith) hsb.le
  have e3 : s b * (S t0 + 4 * (t0 : ℝ) / s b) = s b * S t0 + 4 * t0 := by
    field_simp
  nlinarith



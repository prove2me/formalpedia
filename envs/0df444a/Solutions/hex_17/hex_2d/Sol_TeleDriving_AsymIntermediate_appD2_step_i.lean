-- Prove2me | solution 1 for TeleDriving.AsymIntermediate.appD2_step_i
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T18:04:37.706878+00:00
-- url     : https://prove2.me/submissions/b133bc36-1b1a-4e6f-bf63-0033ae523aa4

import Mathlib
import Definitions.hex_0a.hex_9a.Def_TeleDriving_ScarceFleet_Model
set_option autoImplicit false
namespace TeleDriving.AsymIntermediate

lemma alg (L al m A B q1 q2 : ℝ) (hL : 0 < L) (hal : 1 < al) (hm : al * L < m + 1)
    (hB : 1 ≤ B) (hAB : B < A)
    (h1 : m + 1 - A ^ 2 = L * (1 / A + 1)) (h2 : m + 1 - B ^ 2 = L * (1 / B + 1)) :
    B * (al - 1) < 3 / 2 := by
  have hA : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have e1 : (m + 1 - A ^ 2 - L) * A = L := by
    have := h1; field_simp at this; nlinarith [this]
  have e2 : (m + 1 - B ^ 2 - L) * B = L := by
    have := h2; field_simp at this; nlinarith [this]
  have key : A * B * (A + B) = L := by
    have h3 : (A - B) * (A * B * (A + B) - L) = 0 := by nlinarith [e1, e2]
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · linarith
  have hB3 : 2 * B ^ 3 < L := by
    rw [← key]; nlinarith [mul_pos hB0 hB0, mul_pos hA hB0]
  have : B * (al - 1) * L < 3 / 2 * L := by
    nlinarith [mul_pos hB0 hB0, mul_pos hB0 hL]
  nlinarith

lemma rho_eq (s lam q : ℝ) (m : ℕ) (hq : 0 < q) (hl : 0 < lam) (hs : 0 < s)
    (hqm : q ≤ m) :
    TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q
      = lam * (s / Real.sqrt ((m : ℝ) - q + 1) + s) / q := by
  have hp : 0 < Real.sqrt ((m : ℝ) - q + 1) := Real.sqrt_pos.mpr (by linarith)
  unfold TeleDriving.ScarceFleet.rho TeleDriving.ScarceFleet.muBesbes
  have : 0 < s / Real.sqrt ((m : ℝ) - q + 1) + s := by positivity
  field_simp

theorem main (s alpha : ℝ) (hs : 0 < s) (ha1 : 1 < alpha) (ha2 : alpha < 2)
    (q1 q2 : ℝ → ℝ)
    (hq : ∀ᶠ lam in Filter.atTop,
      lam * s ≤ q1 lam ∧ q1 lam < q2 lam ∧ q2 lam ≤ (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q1 lam) = 1 ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q2 lam) = 1) :
    (∃ K : ℕ, ∀ᶠ lam in Filter.atTop, TeleDriving.ScarceFleet.mLam alpha s lam - ⌊q2 lam⌋₊ ≤ K) ∧
    ∃ C : ℝ, ∀ᶠ lam in Filter.atTop,
      ∏ k ∈ Finset.Ioc ⌊q2 lam⌋₊ (TeleDriving.ScarceFleet.mLam alpha s lam),
        TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ) ≤ C := by
  obtain ⟨K, hK⟩ := exists_nat_ge (3 / (2 * (alpha - 1)) ^ 2 * 0 + (3 / (2 * (alpha - 1))) ^ 2)
  have hpos : 0 < alpha - 1 := by linarith
  -- main pointwise estimate
  have main : ∀ᶠ lam in Filter.atTop,
      (TeleDriving.ScarceFleet.mLam alpha s lam - ⌊q2 lam⌋₊ ≤ K) ∧
      ∏ k ∈ Finset.Ioc ⌊q2 lam⌋₊ (TeleDriving.ScarceFleet.mLam alpha s lam),
        TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ) ≤ 2 ^ K := by
    filter_upwards [hq, Filter.eventually_gt_atTop (0 : ℝ)] with lam h hl
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    set m := TeleDriving.ScarceFleet.mLam alpha s lam with hmdef
    have hmle : (m : ℝ) ≤ alpha * lam * s := Nat.floor_le (by positivity)
    have hmlt : alpha * lam * s < m + 1 := Nat.lt_floor_add_one _
    have hls : 0 < lam * s := by positivity
    have hq1 : 0 < q1 lam := by linarith
    have hq2 : 0 < q2 lam := by linarith
    have hq1m : q1 lam ≤ m := by linarith
    rw [rho_eq s lam _ m hq1 hl hs hq1m] at h4
    rw [rho_eq s lam _ m hq2 hl hs h3] at h5
    set A := Real.sqrt ((m : ℝ) - q1 lam + 1) with hA
    set B := Real.sqrt ((m : ℝ) - q2 lam + 1) with hB
    have hA2 : A ^ 2 = (m : ℝ) - q1 lam + 1 := Real.sq_sqrt (by linarith)
    have hB2 : B ^ 2 = (m : ℝ) - q2 lam + 1 := Real.sq_sqrt (by linarith)
    have hB1 : 1 ≤ B := by
      rw [hB]; apply Real.one_le_sqrt.mpr; linarith
    have hAB : B < A := by
      rw [hB, hA]; apply Real.sqrt_lt_sqrt <;> linarith
    have hA0 : 0 < A := by linarith
    have hB0 : 0 < B := by linarith
    have c1 : q1 lam = lam * s * (1 / A + 1) := by
      field_simp at h4 ⊢; nlinarith [h4]
    have c2 : q2 lam = lam * s * (1 / B + 1) := by
      field_simp at h5 ⊢; nlinarith [h5]
    have hbd := alg (lam * s) alpha m A B (q1 lam) (q2 lam) hls ha1 (by linarith) hB1 hAB
      (by rw [← c1]; linarith) (by rw [← c2]; linarith)
    have hBle : B ≤ 3 / (2 * (alpha - 1)) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have hB2le : B ^ 2 ≤ K := by
      have : B ^ 2 ≤ (3 / (2 * (alpha - 1))) ^ 2 := by gcongr
      linarith
    have hfl : (q2 lam) < ⌊q2 lam⌋₊ + 1 := Nat.lt_floor_add_one _
    have hflle : ((⌊q2 lam⌋₊ : ℕ) : ℝ) ≤ m := by
      exact le_trans (Nat.floor_le hq2.le) h3
    have hmf : m - ⌊q2 lam⌋₊ ≤ K := by
      have : ((m - ⌊q2 lam⌋₊ : ℕ) : ℝ) ≤ K := by
        rw [Nat.cast_sub (by exact_mod_cast hflle)]; linarith
      exact_mod_cast this
    refine ⟨hmf, ?_⟩
    have hcard : (Finset.Ioc ⌊q2 lam⌋₊ m).card ≤ K := by
      rw [Nat.card_Ioc]; exact hmf
    calc ∏ k ∈ Finset.Ioc ⌊q2 lam⌋₊ m,
          TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ)
        ≤ ∏ _k ∈ Finset.Ioc ⌊q2 lam⌋₊ m, (2 : ℝ) := by
          apply Finset.prod_le_prod
          · intro k hk
            have hk' := Finset.mem_Ioc.mp hk
            have hkq : q2 lam < k := by
              have : ((⌊q2 lam⌋₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk'.1
              push_cast at this; linarith
            have hk0 : (0 : ℝ) < k := by linarith
            have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk'.2
            rw [rho_eq s lam _ m hk0 hl hs hkm]
            have : 0 < Real.sqrt ((m : ℝ) - k + 1) := Real.sqrt_pos.mpr (by linarith)
            positivity
          · intro k hk
            have hk' := Finset.mem_Ioc.mp hk
            have hkq : q2 lam < k := by
              have : ((⌊q2 lam⌋₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk'.1
              push_cast at this; linarith
            have hk0 : (0 : ℝ) < k := by linarith
            have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk'.2
            have hkl : lam * s < k := by linarith
            rw [rho_eq s lam _ m hk0 hl hs hkm, div_le_iff₀ hk0]
            have hp : 1 ≤ Real.sqrt ((m : ℝ) - k + 1) :=
              Real.one_le_sqrt.mpr (by linarith)
            have : s / Real.sqrt ((m : ℝ) - k + 1) ≤ s := by
              rw [div_le_iff₀ (by linarith)]; nlinarith
            have h2s : lam * (s / Real.sqrt ((m : ℝ) - k + 1) + s) ≤ lam * (s + s) :=
              mul_le_mul_of_nonneg_left (by linarith) hl.le
            linarith [mul_comm lam s]
      _ = 2 ^ (Finset.Ioc ⌊q2 lam⌋₊ m).card := by simp
      _ ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hcard
  refine ⟨⟨K, main.mono fun lam h => h.1⟩, ⟨2 ^ K, main.mono fun lam h => h.2⟩⟩

end TeleDriving.AsymIntermediate

theorem solution (s alpha : ℝ) (hs : 0 < s) (ha1 : 1 < alpha) (ha2 : alpha < 2)
    (q1 q2 : ℝ → ℝ)
    (hq : ∀ᶠ lam in Filter.atTop,
      lam * s ≤ q1 lam ∧ q1 lam < q2 lam ∧ q2 lam ≤ (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q1 lam) = 1 ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q2 lam) = 1) :
    (∃ K : ℕ, ∀ᶠ lam in Filter.atTop, TeleDriving.ScarceFleet.mLam alpha s lam - ⌊q2 lam⌋₊ ≤ K) ∧
    ∃ C : ℝ, ∀ᶠ lam in Filter.atTop,
      ∏ k ∈ Finset.Ioc ⌊q2 lam⌋₊ (TeleDriving.ScarceFleet.mLam alpha s lam),
        TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ) ≤ C :=
  TeleDriving.AsymIntermediate.main s alpha hs ha1 ha2 q1 q2 hq

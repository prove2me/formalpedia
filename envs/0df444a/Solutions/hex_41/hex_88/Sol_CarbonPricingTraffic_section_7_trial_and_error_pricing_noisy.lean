-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_trial_and_error_pricing_noisy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:24:41.387809+00:00
-- url     : https://prove2.me/submissions/3cbda42c-9181-444e-9a3b-f96cf0046e75

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_dd.Thm_CarbonPricingTraffic_section_7_robust_price_implementation_error

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B ν α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (M : ℝ) (hM : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B - ν} M)
    (lam obs : ℕ → ℝ) (hobs : ∀ k, |obs k - N.G1 g (xs (lam k))| ≤ ν) (h0 : lam 0 = 0)
    (hstep : ∀ k, lam (k + 1) = max 0 (lam k + α * (obs k - B))) :
    (∀ k, 0 ≤ lam k ∧ lam k ≤ M) ∧
    ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), N.G1 g (xs (lam k))) / ((n : ℝ) + 1) - B ≤
      ν + M / (α * ((n : ℝ) + 1)) := by
  set K := ∑ ip, g ip ^ 2 with hKdef
  have hK : 0 ≤ K := Finset.sum_nonneg fun ip _ => sq_nonneg _
  set Gf : ℝ → ℝ := fun t => N.G1 g (xs t) with hGf
  have lip : ∀ s t, 0 ≤ s → 0 ≤ t → μ * |Gf t - Gf s| ≤ |t - s| * K := fun s t hs ht =>
    (section_7_robust_price_implementation_error N τ μ hμ hsm g s t (xs s) (xs t)
      (hxs s hs) (hxs t ht)).1
  obtain ⟨⟨hM0, hMB⟩, -⟩ := hM
  have hGM : Gf M ≤ B - ν := hMB _ (hxs M hM0)
  have inv : ∀ k, 0 ≤ lam k ∧ lam k ≤ M := by
    intro k
    induction k with
    | zero => rw [h0]; exact ⟨le_refl 0, hM0⟩
    | succ k ih =>
      obtain ⟨hk0, hkM⟩ := ih
      rw [hstep k]
      refine ⟨le_max_left _ _, max_le hM0 ?_⟩
      have h2 := lip (lam k) M hk0 hM0
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ M - lam k)] at h2
      have h3 : μ * (Gf (lam k) - Gf M) ≤ (M - lam k) * K := by
        have := le_abs_self (Gf (lam k) - Gf M)
        rw [abs_sub_comm] at this
        nlinarith [mul_le_mul_of_nonneg_left this hμ.le]
      have hob : obs k ≤ Gf (lam k) + ν := by
        have := (abs_le.mp (hobs k)).2
        simp only [hGf]; linarith
      have h4 : μ * (α * (obs k - B)) ≤ μ * (M - lam k) := by
        calc μ * (α * (obs k - B)) ≤ α * (μ * (Gf (lam k) - Gf M)) := by
              have h5 : 0 ≤ α * μ * ((B - ν) - Gf M) := by
                apply mul_nonneg (mul_nonneg hα.le hμ.le); linarith
              have h6 : 0 ≤ α * μ * (Gf (lam k) + ν - obs k) := by
                apply mul_nonneg (mul_nonneg hα.le hμ.le); linarith
              nlinarith
          _ ≤ α * ((M - lam k) * K) := mul_le_mul_of_nonneg_left h3 hα.le
          _ = (M - lam k) * (α * K) := by ring
          _ ≤ (M - lam k) * μ := mul_le_mul_of_nonneg_left hαK (by linarith)
          _ = μ * (M - lam k) := by ring
      have := le_of_mul_le_mul_left h4 hμ
      linarith
  refine ⟨inv, fun n => ?_⟩
  -- accumulate the observed excesses
  have hacc : ∀ j, α * ∑ k ∈ Finset.range j, (Gf (lam k) - ν - B) ≤ lam j := by
    intro j
    induction j with
    | zero => rw [h0]; simp
    | succ j ih =>
      have h3 : lam j + α * (obs j - B) ≤ lam (j + 1) := by
        rw [hstep j]; exact le_max_right _ _
      have hob : Gf (lam j) - ν ≤ obs j := by
        have := (abs_le.mp (hobs j)).1
        simp only [hGf]; linarith
      have : α * (Gf (lam j) - ν - B) ≤ α * (obs j - B) :=
        mul_le_mul_of_nonneg_left (by linarith) hα.le
      rw [Finset.sum_range_succ, mul_add]
      linarith
  have h := (hacc (n + 1)).trans (inv (n + 1)).2
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  push_cast at h
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpos : 0 < α * ((n : ℝ) + 1) := by positivity
  set S := ∑ k ∈ Finset.range (n + 1), N.G1 g (xs (lam k))
  have e1 : S / ((n : ℝ) + 1) - B - ν = (S - ((n : ℝ) + 1) * ν - ((n : ℝ) + 1) * B) /
      ((n : ℝ) + 1) := by
    field_simp
    ring
  have e2 : (S - ((n : ℝ) + 1) * ν - ((n : ℝ) + 1) * B) / ((n : ℝ) + 1) ≤
      M / (α * ((n : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hn hpos]
    nlinarith
  linarith

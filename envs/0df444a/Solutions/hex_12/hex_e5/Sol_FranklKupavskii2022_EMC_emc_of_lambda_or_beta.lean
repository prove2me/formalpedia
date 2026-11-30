-- Prove2me | solution 1 for FranklKupavskii2022.EMC.emc_of_lambda_or_beta
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:08:10.821145+00:00
-- url     : https://prove2.me/submissions/ea12b3f4-f6f8-472c-92e4-4e6141d6fc49

import Mathlib
import Definitions.hex_04.hex_dc.Def_FranklKupavskii2022_EMC_matchingNumber
import Definitions.hex_4a.hex_47.Def_FranklKupavskii2022_EMC_IsInitial
import Definitions.hex_69.hex_0d.Def_FranklKupavskii2022_EMC_trace
import Theorems.hex_93.hex_90.Thm_FranklKupavskii2022_EMC_emc_of_trace_empty_bound

open FinsetFamily FranklKupavskii2022.EMC

theorem L16m_choose_succ (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (m.choose k : ℝ) * k = (m.choose (k - 1) : ℝ) * ((m : ℝ) - ((k : ℝ) - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h := Nat.choose_succ_right_eq m j
  have hjm : j ≤ m := by omega
  have h' : ((m.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((m.choose j * (m - j) : ℕ) : ℝ) := by rw [h]
  push_cast [hjm] at h'
  push_cast
  rw [h']; ring

theorem L16m_real (A C Cmk β ε s k Y : ℝ) (hA : A = β * Cmk)
    (hβ : β ≤ (1666 / 1000 - 1) * k / ((1666 / 1000) ^ 2 * (k - 1)) - ε)
    (hcs : Cmk * k = C * Y) (hC : 0 ≤ C) (hCmk : 0 ≤ Cmk) (hk : 2 ≤ k) (hε : 0 < ε) (hs : 10 ≤ s)
    (hYu : Y ≤ (1666 / 1000 + ε) * s * (k - 1))
    (hYl : 1666 / 1000 * s * (k - 1) - 2 * (k - 1) ≤ Y) :
    A ≤ s * (666 / 1666) * C := by
  have hk1 : 0 < k - 1 := by linarith
  set a : ℝ := (666 / 1000) / (1666 / 1000) ^ 2 with ha
  have ecoef : (1666 / 1000 - 1) * k / ((1666 / 1000) ^ 2 * (k - 1)) = a * k / (k - 1) := by
    rw [ha]; field_simp; ring
  rw [ecoef] at hβ
  have h1 : A * k ≤ (a * k / (k - 1) - ε) * (C * Y) := by
    rw [hA, ← hcs]
    have := mul_le_mul_of_nonneg_right hβ hCmk
    have hk0 : 0 ≤ k := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this hk0]
  have hY0 : 0 ≤ Y := by nlinarith
  have h2 : (a * k / (k - 1)) * (C * Y) ≤ (a * k / (k - 1)) * (C * ((1666 / 1000 + ε) * s * (k - 1))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYu hC) (by rw [ha]; positivity)
  have e2 : (a * k / (k - 1)) * (C * ((1666 / 1000 + ε) * s * (k - 1))) =
      a * k * C * (1666 / 1000 + ε) * s := by field_simp
  have h3 : ε * (C * (1666 / 1000 * s * (k - 1) - 2 * (k - 1))) ≤ ε * (C * Y) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYl hC) hε.le
  have h4 : a * k * s ≤ 1666 / 1000 * s * (k - 1) - 2 * (k - 1) := by
    rw [ha]; nlinarith
  have h5 : ε * C * (a * k * s) ≤ ε * C * (1666 / 1000 * s * (k - 1) - 2 * (k - 1)) :=
    mul_le_mul_of_nonneg_left h4 (mul_nonneg hε.le hC)
  have h6 : A * k ≤ (s * (666 / 1666) * C) * k := by
    have e3 : s * (666 / 1666 : ℝ) * C * k = a * (1666 / 1000) * s * C * k := by rw [ha]; ring
    rw [e3]
    have : (a * k / (k - 1) - ε) * (C * Y) = (a * k / (k - 1)) * (C * Y) - ε * (C * Y) := by ring
    rw [this] at h1
    nlinarith
  exact le_of_mul_le_mul_right h6 (by linarith)

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ,
      n = ⌈(s : ℝ) + (1666 / 1000 + ε) * s * ((k : ℝ) - 1)⌉₊ →
      ∀ F : Finset (Finset ℕ), F ⊆ (Finset.Icc 1 n).powersetCard k → IsInitial n k F →
      matchingNumber F ≤ s →
      ∀ q' lam β : ℝ,
        q' * ((∂ (trace s F ∅)).card : ℝ) = ((trace s F ∅).card : ℝ) →
        0 < lam → 0 < β →
        ((∂ (trace s F ∅)).card : ℝ) = lam * ((n - s - 1).choose (k - 1) : ℝ) →
        ((trace s F ∅).card : ℝ) = β * ((n - s - 1).choose k : ℝ) →
        (lam ≤ s * (1666 / 1000 - 1) / (q' * (1666 / 1000)) ∨
          β ≤ (1666 / 1000 - 1) * k / ((1666 / 1000) ^ 2 * ((k : ℝ) - 1)) - ε) →
        F.card ≤ n.choose k - (n - s).choose k := by
  obtain ⟨s₁, hs₁⟩ := emc_of_trace_empty_bound ε hε
  refine ⟨max s₁ 10, fun s hs k hk n hn F hF hinit hν q' lam β hq hlam hβ hsh htr hor => ?_⟩
  have hs1 : s₁ ≤ s := le_trans (le_max_left _ _) hs
  have hs10 : (10 : ℝ) ≤ s := by exact_mod_cast le_trans (le_max_right _ _) hs
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  apply hs₁ s hs1 k hk n hn F hF hinit hν
  set A : ℝ := ((trace s F ∅).card : ℝ) with hA
  set D : ℝ := ((∂ (trace s F ∅)).card : ℝ) with hD
  set C : ℝ := ((n - s - 1).choose (k - 1) : ℝ) with hC
  have hC0 : 0 ≤ C := by positivity
  have hD0 : 0 ≤ D := by positivity
  have hA0 : 0 ≤ A := by positivity
  rcases hor with h27 | h28
  · -- (27)
    rcases le_or_gt q' 0 with hq0 | hq0
    · have : A ≤ 0 := by rw [← hq]; exact mul_nonpos_of_nonpos_of_nonneg hq0 hD0
      have : 0 ≤ s * (666 / 1666 : ℝ) * C := by positivity
      linarith
    · rw [le_div_iff₀ (by positivity)] at h27
      have e : A = q' * lam * C := by rw [← hq, hsh]; ring
      have : lam * q' * C * (1666 / 1000) ≤ s * (1666 / 1000 - 1) * C :=
        by nlinarith [mul_le_mul_of_nonneg_right h27 hC0]
      rw [e]; nlinarith
  · -- (28)
    set X : ℝ := (s : ℝ) + (1666 / 1000 + ε) * s * ((k : ℝ) - 1) with hX
    have hK1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    have hsK0 : (0 : ℝ) ≤ s * ((k : ℝ) - 1) := by positivity
    have hX0 : 0 ≤ X := by
      have : 0 ≤ (1666 / 1000 + ε) * (s * ((k : ℝ) - 1)) := mul_nonneg (by linarith) hsK0
      rw [hX]; nlinarith
    have hnge : X ≤ n := by rw [hn]; exact Nat.le_ceil _
    have hnlt : (n : ℝ) < X + 1 := by rw [hn]; exact Nat.ceil_lt_add_one hX0
    have hsK : (10 : ℝ) ≤ s * ((k : ℝ) - 1) := by nlinarith
    have hεsK : 0 ≤ ε * (s * ((k : ℝ) - 1)) := mul_nonneg hε.le hsK0
    have hsn : s + 1 ≤ n := by
      have h : ((s + 1 : ℕ) : ℝ) ≤ n := by push_cast; rw [hX] at hnge; nlinarith
      exact Nat.cast_le.mp h
    have hm : ((n - s - 1 : ℕ) : ℝ) = (n : ℝ) - s - 1 := by
      push_cast [Nat.sub_sub, hsn]; ring
    have hkm : k ≤ n - s - 1 := by
      have h : (k : ℝ) ≤ ((n - s - 1 : ℕ) : ℝ) := by rw [hm, hX] at *; nlinarith
      exact Nat.cast_le.mp h
    have hcs := L16m_choose_succ (n - s - 1) k (by omega) hkm
    apply L16m_real A C ((n - s - 1).choose k : ℝ) β ε s k _ htr h28 hcs hC0 (by positivity) hkr hε hs10
    · rw [hm]; rw [hX] at hnlt; nlinarith
    · rw [hm]; rw [hX] at hnge; nlinarith

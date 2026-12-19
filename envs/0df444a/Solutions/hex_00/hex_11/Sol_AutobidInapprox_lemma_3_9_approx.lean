-- Prove2me | solution 1 for AutobidInapprox.lemma_3_9_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:32:39.550233+00:00
-- url     : https://prove2.me/submissions/9a254106-9fb1-4d03-8bd6-c7418c8a32b6

import Mathlib
import Theorems.hex_9c.hex_f7.Thm_AutobidInapprox_reserve_sim_price_approx
import Theorems.hex_d8.hex_da.Thm_AutobidInapprox_not_gadget_high_approx
import Theorems.hex_f8.hex_86.Thm_AutobidInapprox_not_gadget_low_approx

noncomputable section
open Classical

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (ε β : ℝ)
    (a o A₂ B₂ A₃ B₃ : N) (i₁ i₂ i₃ j₂₁ j₂₂ j₃₁ j₃₂ : S)
    (hoa : o ≠ a) (hoA₂ : o ≠ A₂) (hoB₂ : o ≠ B₂) (hoA₃ : o ≠ A₃) (hoB₃ : o ≠ B₃)
    (hAB₂ : A₂ ≠ B₂) (hAB₃ : A₃ ≠ B₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (g2a : j₂₁ ≠ j₂₂) (g2b : j₂₁ ≠ i₂) (g2c : j₂₂ ≠ i₂)
    (g3a : j₃₁ ≠ j₃₂) (g3b : j₃₁ ≠ i₃) (g3c : j₃₂ ≠ i₃)
    (va : I.val a i₁ = 1 / I.M) (vi₁ : ∀ i, i ≠ a → i ≠ o → I.val i i₁ = 0)
    (vo1 : I.val o i₁ = 1 + ε) (vo2 : I.val o i₂ = 1) (vo3 : I.val o i₃ = 1 / I.M)
    (vo0 : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → I.val o j = 0)
    (vA₂1 : I.val A₂ j₂₁ = 0) (vA₂2 : I.val A₂ j₂₂ = 2 * (1 + 2 * ε))
    (vA₂t : I.val A₂ i₂ = 1 + 2 * ε)
    (vB₂1 : I.val B₂ j₂₁ = (1 + 2 * ε) / 2) (vB₂2 : I.val B₂ j₂₂ = 1 + 2 * ε)
    (vB₂t : I.val B₂ i₂ = (1 + 2 * ε) / 2)
    (vA₂0 : ∀ j, j ≠ j₂₁ → j ≠ j₂₂ → j ≠ i₂ → I.val A₂ j = 0)
    (vB₂0 : ∀ j, j ≠ j₂₁ → j ≠ j₂₂ → j ≠ i₂ → I.val B₂ j = 0)
    (w₂1 : ∀ i, i ≠ A₂ → i ≠ B₂ → I.val i j₂₁ = 0) (w₂2 : ∀ i, i ≠ A₂ → i ≠ B₂ → I.val i j₂₂ = 0)
    (vi₂ : ∀ i, i ≠ A₂ → i ≠ B₂ → i ≠ o → I.val i i₂ = 0)
    (vA₃1 : I.val A₃ j₃₁ = 0) (vA₃2 : I.val A₃ j₃₂ = 2) (vA₃t : I.val A₃ i₃ = 1)
    (vB₃1 : I.val B₃ j₃₁ = 1 / 2) (vB₃2 : I.val B₃ j₃₂ = 1) (vB₃t : I.val B₃ i₃ = 1 / 2)
    (vA₃0 : ∀ j, j ≠ j₃₁ → j ≠ j₃₂ → j ≠ i₃ → I.val A₃ j = 0)
    (vB₃0 : ∀ j, j ≠ j₃₁ → j ≠ j₃₂ → j ≠ i₃ → I.val B₃ j = 0)
    (w₃1 : ∀ i, i ≠ A₃ → i ≠ B₃ → I.val i j₃₁ = 0) (w₃2 : ∀ i, i ≠ A₃ → i ≠ B₃ → I.val i j₃₂ = 0)
    (vi₃ : ∀ i, i ≠ A₃ → i ≠ B₃ → i ≠ o → I.val i i₃ = 0)
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : β < 1 / 6) (hβε : β * (2 + 2 * ε) < ε)
    (hM : 1 + 2 * ε < (1 - β) ^ 4 * I.M) (hM2 : 2 < (1 - β) * I.M)
    (hA : (1 + β) * ((1 + ε) / I.M) < 1 + ε)
    (hB : (1 + β) * ((1 + ε) / I.M + (1 + 2 * ε) / (1 - β) ^ 2) < 2 + ε)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    (m a = I.M → (1 - β) ^ 3 * m o ≤ 1 + 2 * ε) ∧ (m a ≤ 1 + ε → (1 - β) * I.M ≤ m o) := by
  have h1β : 0 < 1 - β := by linarith
  have hq4 : (1 - β) ^ 4 ≤ 1 - β := by
    have : (1 - β) ^ 4 = (1 - β) * (1 - β) ^ 3 := by ring
    have h3 : (1 - β) ^ 3 ≤ 1 := pow_le_one₀ h1β.le (by linarith)
    nlinarith
  have hMpos : 0 < I.M := by
    by_contra hc; push Not at hc
    have : (1 - β) ^ 4 * I.M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  have hMβ : 1 < (1 - β) * I.M := by nlinarith
  -- simulated reserve prices
  obtain ⟨hP2, hP2u⟩ := reserve_sim_price_approx I (1 + 2 * ε) β A₂ B₂ o j₂₁ j₂₂ i₂ hAB₂ hoA₂ hoB₂
    g2a g2b g2c vA₂1 vA₂2 vA₂t vB₂1 vB₂2 vB₂t vA₂0 vB₂0 w₂1 w₂2 vi₂ (by linarith) hβ0 hβ hM2 m x h
  obtain ⟨hP3, -⟩ := reserve_sim_price_approx I 1 β A₃ B₃ o j₃₁ j₃₂ i₃ hAB₃ hoA₃ hoB₃
    g3a g3b g3c vA₃1 (by rw [vA₃2]; norm_num) (by rw [vA₃t]) vB₃1 (by rw [vB₃2]) vB₃t vA₃0 vB₃0
    w₃1 w₃2 vi₃ one_pos hβ0 hβ hM2 m x h
  -- the price on i₁ is the input's bid
  have bid : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  have hma := (h.1 a).1
  have hP1 : I.highestOther m o i₁ = m a * (1 / I.M) := by
    have hnn : 0 ≤ m a * (1 / I.M) := mul_nonneg (by linarith) (div_nonneg zero_le_one hMpos.le)
    apply le_antisymm
    · unfold Instance.highestOther
      refine (Finset.fold_max_le _).2 ⟨hnn, ?_⟩
      intro i hi
      have hio : i ≠ o := Finset.ne_of_mem_erase hi
      by_cases hia : i = a
      · rw [hia, bid, va]
      · rw [bid, vi₁ i hia hio, mul_zero]; exact hnn
    · have : I.bid m a i₁ ≤ I.highestOther m o i₁ :=
        (Finset.le_fold_max _).2
          (Or.inr ⟨a, Finset.mem_erase.2 ⟨Ne.symm hoa, Finset.mem_univ _⟩, le_rfl⟩)
      rwa [bid, va] at this
  constructor
  · intro hM'
    have hP1' : I.highestOther m o i₁ = 1 := by
      rw [hP1, hM', mul_one_div, div_self hMpos.ne']
    exact not_gadget_high_approx I ε β o i₁ i₂ i₃ h12 h13 h23 vo1 vo2 vo3 vo0 hε hβ0 hβε hM
      m x h hP1' hP2 hP2u hP3
  · intro hlow
    have hP1' : I.highestOther m o i₁ ≤ (1 + ε) / I.M := by
      rw [hP1, mul_one_div]
      exact div_le_div_of_nonneg_right hlow hMpos.le
    exact not_gadget_low_approx I ε β o i₁ i₂ i₃ h12 h13 h23 vo1 vo2 vo3 vo0 hε hβ0 (by linarith)
      hMβ hA hB m x h hP1' hP2u hP3

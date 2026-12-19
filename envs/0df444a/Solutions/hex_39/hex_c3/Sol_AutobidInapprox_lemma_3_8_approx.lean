-- Prove2me | solution 1 for AutobidInapprox.lemma_3_8_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:37:04.932306+00:00
-- url     : https://prove2.me/submissions/a82ca6c0-53f0-43ad-9994-daf55aebde45

import Mathlib
import Theorems.hex_9c.hex_f7.Thm_AutobidInapprox_reserve_sim_price_approx
import Theorems.hex_da.hex_eb.Thm_AutobidInapprox_nand_gadget_high_approx
import Theorems.hex_9c.hex_f1.Thm_AutobidInapprox_nand_gadget_low_approx

noncomputable section
open Classical

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (ε β : ℝ)
    (a b o A₃ B₃ A₄ B₄ : N) (i₁ i₂ i₃ i₄ j₃₁ j₃₂ j₄₁ j₄₂ : S)
    (hoa : o ≠ a) (hob : o ≠ b) (hoA₃ : o ≠ A₃) (hoB₃ : o ≠ B₃) (hoA₄ : o ≠ A₄) (hoB₄ : o ≠ B₄)
    (hAB₃ : A₃ ≠ B₃) (hAB₄ : A₄ ≠ B₄)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄) (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (g3a : j₃₁ ≠ j₃₂) (g3b : j₃₁ ≠ i₃) (g3c : j₃₂ ≠ i₃)
    (g4a : j₄₁ ≠ j₄₂) (g4b : j₄₁ ≠ i₄) (g4c : j₄₂ ≠ i₄)
    -- the NAND gadget
    (va : I.val a i₁ = 1 / (2 * I.M)) (vi₁ : ∀ i, i ≠ a → i ≠ o → I.val i i₁ = 0)
    (vb : I.val b i₂ = 1 / (2 * I.M)) (vi₂ : ∀ i, i ≠ b → i ≠ o → I.val i i₂ = 0)
    (vo1 : I.val o i₁ = 1 / 2 + ε) (vo2 : I.val o i₂ = 1 / 2 + ε) (vo3 : I.val o i₃ = 1)
    (vo4 : I.val o i₄ = 1 / (2 * I.M))
    (vo0 : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → j ≠ i₄ → I.val o j = 0)
    -- the reserve gadget on i₃ (reserve value 1 + 3ε)
    (vA₃1 : I.val A₃ j₃₁ = 0) (vA₃2 : I.val A₃ j₃₂ = 2 * (1 + 3 * ε))
    (vA₃t : I.val A₃ i₃ = 1 + 3 * ε)
    (vB₃1 : I.val B₃ j₃₁ = (1 + 3 * ε) / 2) (vB₃2 : I.val B₃ j₃₂ = 1 + 3 * ε)
    (vB₃t : I.val B₃ i₃ = (1 + 3 * ε) / 2)
    (vA₃0 : ∀ j, j ≠ j₃₁ → j ≠ j₃₂ → j ≠ i₃ → I.val A₃ j = 0)
    (vB₃0 : ∀ j, j ≠ j₃₁ → j ≠ j₃₂ → j ≠ i₃ → I.val B₃ j = 0)
    (w₃1 : ∀ i, i ≠ A₃ → i ≠ B₃ → I.val i j₃₁ = 0) (w₃2 : ∀ i, i ≠ A₃ → i ≠ B₃ → I.val i j₃₂ = 0)
    (vi₃ : ∀ i, i ≠ A₃ → i ≠ B₃ → i ≠ o → I.val i i₃ = 0)
    -- the reserve gadget on i₄ (reserve value 1/2)
    (vA₄1 : I.val A₄ j₄₁ = 0) (vA₄2 : I.val A₄ j₄₂ = 1) (vA₄t : I.val A₄ i₄ = 1 / 2)
    (vB₄1 : I.val B₄ j₄₁ = 1 / 4) (vB₄2 : I.val B₄ j₄₂ = 1 / 2) (vB₄t : I.val B₄ i₄ = 1 / 4)
    (vA₄0 : ∀ j, j ≠ j₄₁ → j ≠ j₄₂ → j ≠ i₄ → I.val A₄ j = 0)
    (vB₄0 : ∀ j, j ≠ j₄₁ → j ≠ j₄₂ → j ≠ i₄ → I.val B₄ j = 0)
    (w₄1 : ∀ i, i ≠ A₄ → i ≠ B₄ → I.val i j₄₁ = 0) (w₄2 : ∀ i, i ≠ A₄ → i ≠ B₄ → I.val i j₄₂ = 0)
    (vi₄ : ∀ i, i ≠ A₄ → i ≠ B₄ → i ≠ o → I.val i i₄ = 0)
    -- parameters
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : β < 1 / 6) (hβε : β * (2 + 3 * ε) < ε)
    (hM : 1 + 3 * ε < (1 - β) ^ 4 * I.M) (hM2 : 2 < (1 - β) * I.M)
    (hA : (1 + β) * ((1 + ε) / (2 * I.M) + 1 / 2) < 1 + 2 * ε)
    (hB : (1 + β) * ((1 + ε) / (2 * I.M) + 1 / 2 + (1 + 3 * ε) / (1 - β) ^ 2) < 2 + 2 * ε)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    (m a = I.M → m b = I.M → (1 - β) ^ 3 * m o ≤ 1 + 3 * ε) ∧
      (m a ≤ 1 + ε → (1 - β) * I.M ≤ m o) ∧ (m b ≤ 1 + ε → (1 - β) * I.M ≤ m o)
 := by
  have h1β : 0 < 1 - β := by linarith
  have hMpos : 0 < I.M := by
    by_contra hc; push Not at hc
    have : (1 - β) * I.M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1β.le hc
    linarith
  have hMβ : 1 < (1 - β) * I.M := by linarith
  have hq4 : (1 - β) ^ 4 ≤ 1 := pow_le_one₀ h1β.le (by linarith)
  have hM1 : 1 + ε ≤ I.M := by
    have := mul_le_mul_of_nonneg_right hq4 hMpos.le
    linarith
  have hβε' : β * (1 + 2 * ε) < 2 * ε := by nlinarith
  -- simulated reserve prices
  obtain ⟨hP3, hP3u⟩ := reserve_sim_price_approx I (1 + 3 * ε) β A₃ B₃ o j₃₁ j₃₂ i₃ hAB₃ hoA₃ hoB₃
    g3a g3b g3c vA₃1 vA₃2 vA₃t vB₃1 vB₃2 vB₃t vA₃0 vB₃0 w₃1 w₃2 vi₃ (by linarith) hβ0 hβ hM2 m x h
  obtain ⟨hP4, -⟩ := reserve_sim_price_approx I (1 / 2) β A₄ B₄ o j₄₁ j₄₂ i₄ hAB₄ hoA₄ hoB₄
    g4a g4b g4c vA₄1 (by rw [vA₄2]; norm_num) vA₄t (by rw [vB₄1]; norm_num)
    (by rw [vB₄2]) (by rw [vB₄t]; norm_num) vA₄0 vB₄0 w₄1 w₄2 vi₄ (by norm_num) hβ0 hβ hM2 m x h
  -- the price on an input item is the input's bid
  have bid : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  have key : ∀ (c : N) (i : S), o ≠ c → I.val c i = 1 / (2 * I.M) →
      (∀ k, k ≠ c → k ≠ o → I.val k i = 0) → I.highestOther m o i = m c / (2 * I.M) := by
    intro c i hoc vc vk
    have hmc := (h.1 c).1
    have hnn : 0 ≤ m c / (2 * I.M) := div_nonneg (by linarith) (by linarith)
    have e : I.bid m c i = m c / (2 * I.M) := by rw [bid, vc]; ring
    apply le_antisymm
    · unfold Instance.highestOther
      refine (Finset.fold_max_le _).2 ⟨hnn, ?_⟩
      intro k hk
      have hko : k ≠ o := Finset.ne_of_mem_erase hk
      by_cases hkc : k = c
      · rw [hkc, e]
      · rw [bid, vk k hkc hko, mul_zero]; exact hnn
    · have : I.bid m c i ≤ I.highestOther m o i :=
        (Finset.le_fold_max _).2
          (Or.inr ⟨c, Finset.mem_erase.2 ⟨Ne.symm hoc, Finset.mem_univ _⟩, le_rfl⟩)
      rwa [e] at this
  have hP1 := key a i₁ hoa va vi₁
  have hP2 := key b i₂ hob vb vi₂
  have half : ∀ c : N, m c / (2 * I.M) ≤ 1 / 2 := by
    intro c
    rw [div_le_iff₀ (by linarith)]
    have := (h.1 c).2; linarith
  have lowP : ∀ c : N, m c ≤ 1 + ε → m c / (2 * I.M) ≤ (1 + ε) / (2 * I.M) :=
    fun c hc => div_le_div_of_nonneg_right hc (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro ha hb
    have e : ∀ c : N, m c = I.M → m c / (2 * I.M) = 1 / 2 := by
      intro c hc; rw [hc]; field_simp
    exact nand_gadget_high_approx I ε β o i₁ i₂ i₃ i₄ h12 h13 h14 h23 h24 h34 vo1 vo2 vo3 vo4 vo0
      hε hβ0 hβε (by linarith) m x h (by rw [hP1, e a ha]) (by rw [hP2, e b hb]) hP3 hP3u hP4
  · intro ha
    exact nand_gadget_low_approx I ε β o i₁ i₂ i₃ i₄ h12 h13 h14 h23 h24 h34 vo1 vo2 vo3 vo4 vo0
      hε hβ0 hβε' hM1 hMβ hA hB m x h (by rw [hP1]; exact lowP a ha) (by rw [hP2]; exact half b)
      hP3u hP4
  · intro hb
    have vo0' : ∀ j, j ≠ i₂ → j ≠ i₁ → j ≠ i₃ → j ≠ i₄ → I.val o j = 0 :=
      fun j a1 a2 a3 a4 => vo0 j a2 a1 a3 a4
    exact nand_gadget_low_approx I ε β o i₂ i₁ i₃ i₄ (Ne.symm h12) h23 h24 h13 h14 h34 vo2 vo1 vo3
      vo4 vo0' hε hβ0 hβε' hM1 hMβ hA hB m x h (by rw [hP2]; exact lowP b hb)
      (by rw [hP1]; exact half a) hP3u hP4

-- Prove2me | solution 1 for SetMultCost.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:44:43.305936+00:00
-- url     : https://prove2.me/submissions/bdb2bdf3-5b66-4f92-afb5-d5f168bab587

import Mathlib
import Definitions.hex_09.hex_66.Def_SetMultCost_cfDen
import Definitions.hex_9d.hex_aa.Def_SetMultCost_thresholdSeq
import Definitions.hex_df.hex_51.Def_SetMultCost_IsTauSProduct
import Definitions.hex_e2.hex_e8.Def_SetMultCost_IsMGood
import Theorems.hex_12.hex_62.Thm_SetMultCost_lemma_5_3

section
namespace SetMultCost
namespace Dev.L55

theorem den_mono (a : ℕ → ℤ) (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    ∀ k, 1 ≤ cfDen a k ∧ cfDen a k ≤ cfDen a (k + 1) := by
  intro k
  induction k with
  | zero => have := ha 1 le_rfl; simp [cfDen]; omega
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := ha (k + 2) (by omega)
    refine ⟨by omega, ?_⟩
    show cfDen a (k+1) ≤ a (k+2) * cfDen a (k+1) + cfDen a k
    nlinarith

theorem den_grow (a : ℕ → ℤ) (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    ∀ k : ℕ, ((k : ℕ) : ℤ) + 1 ≤ 2 * cfDen a k ∧ ((k : ℕ) : ℤ) + 2 ≤ 2 * cfDen a (k + 1) := by
  intro k
  induction k with
  | zero =>
    have := (den_mono a ha 0).2
    have h0 : cfDen a 0 = 1 := rfl
    have h1 : cfDen a 1 = cfDen a (0 + 1) := rfl
    have := (den_mono a ha 0).1
    simp only [Nat.cast_zero, zero_add] at *
    omega
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by push_cast; linarith, ?_⟩
    have h3 := ha (k + 2) (by omega)
    have h4 := (den_mono a ha k).1
    have h5 := (den_mono a ha (k+1)).1
    have : cfDen a (k + 2) = a (k+2) * cfDen a (k+1) + cfDen a k := rfl
    push_cast
    nlinarith

theorem toNat_min (x : ℕ∞) (n : ℕ) (h : (((min x (n : ℕ∞)).toNat : ℕ) : ℕ∞) < x) :
    (min x (n : ℕ∞)).toNat = n := by
  by_cases hx : x ≤ n
  · rw [min_eq_left hx] at h
    have : x ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top n) hx
    rw [ENat.coe_toNat this] at h
    exact absurd h (lt_irrefl _)
  · push_neg at hx
    rw [min_eq_right hx.le]; simp

theorem core (a : ℕ → ℤ) (α : ℝ) (h : IsCFValue a α) (hα : 1 / 2 ≤ α) (hα1 : α < 1)
    (m : ℝ) (hm : 0 ≤ m) (κ : ℕ) (hκ : 1 ≤ κ) (t : ℕ) (ht : 1 ≤ t)
    (ρ : ℕ) (aa bb : Fin ρ → ℕ) (hd : ∀ j, aa j + bb j ≤ t)
    (hsum : ⌊6 * m * (κ : ℝ) * ((cfDen a (thresholdIndex a t) * cfDen a (thresholdIndex a t - 1) : ℤ) : ℝ)⌋₊
      < ∑ j, (aa j + bb j)) :
    m ≤ ∑ j, |(aa j : ℝ) * α - (bb j : ℝ)| := by
  have ha := h.1
  have hex : ∃ j, 3 * (t : ℤ) < 2 * cfDen a j := by
    refine ⟨3 * t, ?_⟩
    have := (den_grow a ha (3 * t)).1
    push_cast at this; omega
  have hh : 3 * (t : ℤ) < 2 * cfDen a (thresholdIndex a t) := Nat.sInf_mem hex
  have h1 : 1 ≤ thresholdIndex a t := by
    by_contra hc
    have h0 : thresholdIndex a t = 0 := by omega
    rw [h0] at hh
    have : cfDen a 0 = 1 := rfl
    omega
  generalize thresholdIndex a t = H at hh h1 hsum
  obtain ⟨k, rfl⟩ : ∃ k, H = k + 1 := ⟨H - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hsum
  have hk1 := (den_mono a ha k).1
  have hk2 := (den_mono a ha k).2
  set Q : ℝ := ((cfDen a (k + 1) * cfDen a k : ℤ) : ℝ) with hQ
  have hQ1 : 1 ≤ Q := by
    rw [hQ]
    have : (1 : ℤ) ≤ cfDen a (k + 1) * cfDen a k := by nlinarith
    exact_mod_cast this
  have hterm : ∀ j, ((aa j : ℝ) + (bb j : ℝ)) / (6 * Q) ≤ |(aa j : ℝ) * α - (bb j : ℝ)| := by
    intro j
    have hQ6 : 0 < 6 * Q := by linarith
    by_cases hc : 3 * aa j ≤ aa j + bb j
    · have hc' : (3 : ℝ) * aa j ≤ aa j + bb j := by exact_mod_cast hc
      have ha0 : (0 : ℝ) ≤ aa j := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ bb j := Nat.cast_nonneg _
      have hle : (aa j : ℝ) * α - bb j ≤ 0 := by nlinarith
      rw [abs_of_nonpos hle]
      have : ((aa j : ℝ) + bb j) / (6 * Q) ≤ ((aa j : ℝ) + bb j) / 6 := by
        apply div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      nlinarith
    · push_neg at hc
      have hapos : 0 < aa j := by omega
      have hqk : 3 * ((aa j : ℕ) : ℤ) ≤ 2 * cfDen a (k + 1) := by
        have := hd j
        have : (aa j : ℤ) ≤ t := by omega
        omega
      have := SetMultCost.lemma_5_3 a α h k (bb j : ℤ) (aa j) hapos hqk
      push_cast at this
      have hc' : (aa j : ℝ) + bb j < 3 * aa j := by exact_mod_cast hc
      have hQ' : (2 * (cfDen a k : ℝ) * (cfDen a (k + 1) : ℝ)) = 2 * Q := by
        rw [hQ]; push_cast; ring
      rw [hQ'] at this
      refine le_trans ?_ this
      rw [mul_one_div, div_le_div_iff₀ hQ6 (by linarith)]
      have : 0 ≤ (aa j : ℝ) := Nat.cast_nonneg _
      nlinarith
  calc m ≤ ((∑ j, (aa j + bb j) : ℕ) : ℝ) / (6 * Q) := by
        have h6 : 6 * m * (κ : ℝ) * Q < ((∑ j, (aa j + bb j) : ℕ) : ℝ) := by
          have := Nat.lt_floor_add_one (6 * m * (κ : ℝ) * Q)
          have h2 : ((⌊6 * m * (κ : ℝ) * Q⌋₊ : ℕ) : ℝ) + 1 ≤ ((∑ j, (aa j + bb j) : ℕ) : ℝ) := by
            exact_mod_cast hsum
          linarith
        rw [le_div_iff₀ (by linarith)]
        have hκ' : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
        nlinarith [mul_nonneg hm (sub_nonneg.2 hκ'), mul_nonneg hm (by linarith : (0:ℝ) ≤ Q)]
    _ = ∑ j, ((aa j : ℝ) + (bb j : ℝ)) / (6 * Q) := by
        push_cast; rw [Finset.sum_div]
    _ ≤ _ := Finset.sum_le_sum fun j _ => hterm j

end Dev.L55

theorem chk_lemma_5_5 (r : ℕ → ℕ∞) (a : ℕ → ℤ) (α : ℝ) (h : IsCFValue a α) (hα : 1 / 2 ≤ α) (hα1 : α < 1)
    (m : ℝ) (hm : 0 ≤ m) (κ : ℕ) (hκ : 1 ≤ κ) (Δ : ℕ) :
    IsMGood α m (thresholdSeq r a m κ) (tauS Δ r (thresholdSeq r a m κ)) := by
  refine ⟨by linarith, hα1.le, ?_⟩
  intro i hiS hi1 ρ aa bb hd hsum
  rw [tauS, Finset.mem_filter] at hiS
  obtain ⟨_, hlt⟩ := hiS
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hlt hd hsum
  have hτ : thresholdSeq r a m κ (k + 1) =
      ⌊6 * m * (κ : ℝ) * ((cfDen a (thresholdIndex a (thresholdSeq r a m κ k)) *
        cfDen a (thresholdIndex a (thresholdSeq r a m κ k) - 1) : ℤ) : ℝ)⌋₊ := by
    have e : thresholdSeq r a m κ (k + 1) = _ := rfl
    rw [e] at hlt ⊢
    exact Dev.L55.toNat_min _ _ hlt
  have ht : 1 ≤ thresholdSeq r a m κ k := by
    by_contra hc
    have h0 : thresholdSeq r a m κ k = 0 := by omega
    rw [h0] at hlt
    simp at hlt
  rw [hτ] at hsum
  exact Dev.L55.core a α h hα hα1 m hm κ hκ _ ht ρ aa bb hd hsum

end SetMultCost
end

theorem solution : type_of% @SetMultCost.chk_lemma_5_5 := @SetMultCost.chk_lemma_5_5

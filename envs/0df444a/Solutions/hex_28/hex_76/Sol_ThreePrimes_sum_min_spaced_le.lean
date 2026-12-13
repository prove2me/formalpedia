-- Prove2me | solution 1 for ThreePrimes.sum_min_spaced_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:23:06.952375+00:00
-- url     : https://prove2.me/submissions/1fcab9cf-7a99-43aa-8697-ba10a361189b

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod
import Theorems.hex_57.hex_f5.Thm_ThreePrimes_sum_inv_le_one_add_log

section
open Finset

namespace ElliottHalberstam

theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

theorem distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

theorem distInt_le_abs_sub_intCast (x : ℝ) (z : ℤ) : distInt x ≤ |x - z| := round_le x z

variable {ι : Type*}

variable [DecidableEq ι]

end ElliottHalberstam
end

open Finset ElliottHalberstam
open ThreePrimes
theorem solution {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (s : Finset ι) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (x r - x r')) {Y : ℝ} (hY : 0 ≤ Y)
    (g : ι → ℝ) (hgY : ∀ r ∈ s, g r ≤ Y) (hgd : ∀ r ∈ s, g r * distInt (x r) ≤ 1) :
    ∑ r ∈ s, g r ≤ 2 * Y + 2 / δ * (1 + Real.log (1 / δ)) := by
  set t : ι → ℝ := fun r ↦ x r - round (x r) with ht
  set j : ι → ℕ := fun r ↦ ⌊distInt (x r) / δ⌋₊ with hj
  set J : ℕ := ⌊1 / (2 * δ)⌋₊ with hJ
  have hjle : ∀ r, (j r : ℝ) * δ ≤ distInt (x r) := fun r ↦ by
    have := Nat.floor_le (div_nonneg (distInt_nonneg (x r)) hδ.le)
    rwa [le_div_iff₀ hδ] at this
  have hjlt : ∀ r, distInt (x r) < ((j r : ℝ) + 1) * δ := fun r ↦ by
    have := Nat.lt_floor_add_one (distInt (x r) / δ)
    rwa [div_lt_iff₀ hδ] at this
  have hjJ : ∀ r, j r ≤ J := fun r ↦ Nat.floor_le_floor (by
    rw [div_le_div_iff₀ hδ (by positivity)]
    have := distInt_le_half (x r)
    nlinarith)
  set φ : ι → ℕ × Bool := fun r ↦ (j r, decide (0 ≤ t r)) with hφ
  have hinj : Set.InjOn φ (s : Set ι) := by
    intro r hr r' hr' h
    rw [mem_coe] at hr hr'
    simp only [hφ, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨hjj, hsign⟩ := h
    by_contra hne
    have h1 := hsep r hr r' hr' hne
    have h2 := distInt_le_abs_sub_intCast (x r - x r') (round (x r) - round (x r'))
    have e : x r - x r' - ((round (x r) - round (x r') : ℤ) : ℝ) = t r - t r' := by
      simp only [ht]; push_cast; ring
    rw [e] at h2
    have a1 := hjle r
    have a2 := hjlt r
    have b1 := hjle r'
    have b2 := hjlt r'
    have hjj' : (j r : ℝ) = j r' := by exact_mod_cast hjj
    rw [hjj'] at a1 a2
    have d1 : distInt (x r) = |t r| := rfl
    have d2 : distInt (x r') = |t r'| := rfl
    rw [d1] at a1 a2
    rw [d2] at b1 b2
    have hlt : |t r - t r'| < δ := by
      by_cases hs : 0 ≤ t r
      · have hs' := hsign.1 hs
        rw [abs_of_nonneg hs] at a1 a2
        rw [abs_of_nonneg hs'] at b1 b2
        rw [abs_sub_lt_iff]; constructor <;> linarith
      · have hs' : ¬ 0 ≤ t r' := fun h ↦ hs (hsign.2 h)
        rw [abs_of_neg (not_le.1 hs)] at a1 a2
        rw [abs_of_neg (not_le.1 hs')] at b1 b2
        rw [abs_sub_lt_iff]; constructor <;> linarith
    linarith
  -- split into the innermost shell and the rest
  rw [← sum_filter_add_sum_filter_not s (fun r ↦ j r = 0)]
  have h0 : ∑ r ∈ s.filter (fun r ↦ j r = 0), g r ≤ 2 * Y := by
    have hcard : (s.filter (fun r ↦ j r = 0)).card ≤ 2 := by
      have := card_le_card_of_injOn φ (s := s.filter (fun r ↦ j r = 0))
        (t := {0} ×ˢ (univ : Finset Bool))
        (fun r hr ↦ by
          have hr' := (mem_filter.1 hr).2
          simp [φ, hr', le_or_gt])
        (hinj.mono (fun r hr ↦ (mem_filter.1 (mem_coe.1 hr)).1))
      simpa using this
    calc ∑ r ∈ s.filter (fun r ↦ j r = 0), g r
        ≤ ∑ _r ∈ s.filter (fun r ↦ j r = 0), Y := sum_le_sum fun r hr ↦ hgY r (mem_filter.1 hr).1
      _ = (s.filter (fun r ↦ j r = 0)).card * Y := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * Y := by
          apply mul_le_mul_of_nonneg_right _ hY
          exact_mod_cast hcard
  have h1 : ∑ r ∈ s.filter (fun r ↦ ¬ j r = 0), g r ≤
      2 / δ * ∑ k ∈ Icc 1 J, (1 : ℝ) / k := by
    have hinj' : Set.InjOn φ (s.filter (fun r ↦ ¬ j r = 0) : Set ι) :=
      hinj.mono (fun r hr ↦ (mem_filter.1 (mem_coe.1 hr)).1)
    calc ∑ r ∈ s.filter (fun r ↦ ¬ j r = 0), g r
        ≤ ∑ r ∈ s.filter (fun r ↦ ¬ j r = 0), 1 / ((j r : ℝ) * δ) := by
          refine sum_le_sum fun r hr ↦ ?_
          simp only [mem_filter] at hr
          have hj1 : (1 : ℝ) ≤ j r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hr.2
          have hpos : 0 < (j r : ℝ) * δ := by positivity
          have hd : 0 < distInt (x r) := lt_of_lt_of_le hpos (hjle r)
          have : g r ≤ 1 / distInt (x r) := by rw [le_div_iff₀ hd]; exact hgd r hr.1
          exact this.trans (one_div_le_one_div_of_le hpos (hjle r))
      _ = ∑ p ∈ (s.filter (fun r ↦ ¬ j r = 0)).image φ, 1 / ((p.1 : ℝ) * δ) :=
          (sum_image (f := fun p : ℕ × Bool ↦ 1 / ((p.1 : ℝ) * δ)) hinj').symm
      _ ≤ ∑ p ∈ Icc 1 J ×ˢ (univ : Finset Bool), 1 / ((p.1 : ℝ) * δ) := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun _ _ _ ↦ by positivity
          obtain ⟨r, hr, rfl⟩ := mem_image.1 hp
          simp only [mem_filter] at hr
          exact mem_product.2 ⟨mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hr.2, hjJ r⟩, mem_univ _⟩
      _ = 2 / δ * ∑ k ∈ Icc 1 J, (1 : ℝ) / k := by
          rw [sum_product, mul_sum]
          refine sum_congr rfl fun k hk ↦ ?_
          have hk0 : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.1 hk).1
          simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
          field_simp
          ring
  have hlog : ∑ k ∈ Icc 1 J, (1 : ℝ) / k ≤ 1 + Real.log (1 / δ) := by
    have hl0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
    · rw [hJ0]; simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, sum_empty]
      linarith
    · refine (sum_inv_le_one_add_log J).trans ?_
      have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ0
      have : (J : ℝ) ≤ 1 / δ := by
        refine (Nat.floor_le (by positivity)).trans ?_
        rw [div_le_div_iff₀ (by positivity) hδ]
        linarith
      linarith [Real.log_le_log (by linarith) this]
  have h2 : 2 / δ * ∑ k ∈ Icc 1 J, (1 : ℝ) / k ≤ 2 / δ * (1 + Real.log (1 / δ)) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  linarith

-- Prove2me | solution 1 for ElliottHalberstam.sum_inv_totient_multiples_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:11:15.976022+00:00
-- url     : https://prove2.me/submissions/db48849c-3eb3-413c-ba75-bb77a53ed522

import Mathlib
import Definitions.hex_02.hex_0f.Def_EH_Conductor

open Finset
open ElliottHalberstam
theorem solution {d : ℕ} (hd : 0 < d) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q with d ∣ q, ((q.totient : ℝ))⁻¹ ≤
      ((d.totient : ℝ))⁻¹ * ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ := by
  set S := (Icc 1 Q).filter (d ∣ ·) with hS
  have hφd : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 hd
  have hmem : ∀ k ∈ S.image (· / d), k ∈ Icc 1 Q := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hk
    obtain ⟨hq1, hdq⟩ := mem_filter.1 hq
    rw [mem_Icc] at hq1 ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hd, (Nat.div_le_self q d).trans hq1.2⟩
  calc ∑ q ∈ S, ((q.totient : ℝ))⁻¹
      = ∑ q ∈ S, (((d * (q / d)).totient : ℝ))⁻¹ :=
        sum_congr rfl fun q hq ↦ by rw [Nat.mul_div_cancel' (mem_filter.1 hq).2]
    _ = ∑ k ∈ S.image (· / d), (((d * k).totient : ℝ))⁻¹ := by
        refine (sum_image (s := S) (g := fun q : ℕ ↦ q / d)
          (f := fun k : ℕ ↦ (((d * k).totient : ℝ))⁻¹) fun q₁ h₁ q₂ h₂ h ↦ ?_).symm
        have e₁ := Nat.mul_div_cancel' (mem_filter.1 (mem_coe.1 h₁)).2
        have e₂ := Nat.mul_div_cancel' (mem_filter.1 (mem_coe.1 h₂)).2
        simp only at h
        rw [← e₁, ← e₂, h]
    _ ≤ ∑ k ∈ S.image (· / d), ((d.totient : ℝ))⁻¹ * ((k.totient : ℝ))⁻¹ := by
        refine sum_le_sum fun k hk ↦ ?_
        have hk1 := (mem_Icc.1 (hmem k hk)).1
        have hφk : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.2 hk1
        rw [← mul_inv]
        refine inv_anti₀ (by positivity) ?_
        exact_mod_cast Nat.totient_super_multiplicative d k
    _ ≤ ∑ k ∈ Icc 1 Q, ((d.totient : ℝ))⁻¹ * ((k.totient : ℝ))⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hmem fun _ _ _ ↦ by positivity
    _ = _ := by rw [mul_sum]

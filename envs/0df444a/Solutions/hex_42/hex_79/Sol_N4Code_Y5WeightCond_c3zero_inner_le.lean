-- Prove2me | solution 1 for N4Code.Y5WeightCond_c3zero_inner_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:06.215222+00:00
-- url     : https://prove2.me/submissions/462d8bd1-2ea0-4d20-9b41-4288c0bcd05b

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_01.hex_ed.Thm_N4Code_Y5WeightCond_c3zero_imp_region
import Theorems.hex_2f.hex_ad.Thm_N4Code_Y5WeightCond_c3zero_w5_unique

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (w1 w6 : ℕ)
    (hpar36 : Even (count C 3) ↔ Even (count C 6)) (h3 : count C 3 = 0)
    (hw1pos : 1 ≤ w1) (hw1le : w1 ≤ count C 1) (hw6le : w6 ≤ count C 6) :
    (∑ w5 ∈ Finset.Icc 0 (count C 5),
        if Y5WeightCondC3zero C w1 w5 w6 then Nat.choose (count C 5) w5 else 0) ≤
      if count C 6 + 2 ≤ 2 * w6 ∧ 2 * (count C 1 - w1 + 1) + 2 * w6 ≤ count C 1 + count C 6 then
        Nat.choose (count C 5) (count C 5 / 2)
      else 0 := by
  by_cases hregion : count C 6 + 2 ≤ 2 * w6 ∧ 2 * (count C 1 - w1 + 1) + 2 * w6 ≤ count C 1 + count C 6
  · rw [if_pos hregion]
    let s : Finset ℕ := Finset.Icc 0 (count C 5)
    let f : ℕ → ℕ := fun w5 => if Y5WeightCondC3zero C w1 w5 w6 then Nat.choose (count C 5) w5 else 0
    have hle_pointwise : ∀ w5 ∈ s.filter (fun w5 => Y5WeightCondC3zero C w1 w5 w6),
        f w5 ≤ Nat.choose (count C 5) (count C 5 / 2) := by
      intro w5 hw5
      have hc : Y5WeightCondC3zero C w1 w5 w6 := (Finset.mem_filter.mp hw5).2
      have : f w5 = Nat.choose (count C 5) w5 := by simp [f, hc]
      rw [this]
      exact Nat.choose_le_middle w5 (count C 5)
    have hcard : (s.filter (fun w5 => Y5WeightCondC3zero C w1 w5 w6) |>.card) ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact (Y5WeightCond_c3zero_w5_unique C hb' ha').symm
    calc
      (∑ w5 ∈ s, f w5) =
          ∑ w5 ∈ s.filter (fun w5 => Y5WeightCondC3zero C w1 w5 w6), f w5 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro w5 hw5
        have hc : Y5WeightCondC3zero C w1 w5 w6 := (Finset.mem_filter.mp hw5).2
        simp [f, hc]
      _ ≤ (s.filter (fun w5 => Y5WeightCondC3zero C w1 w5 w6) |>.card) *
            Nat.choose (count C 5) (count C 5 / 2) := by
        simpa [nsmul_eq_mul] using
          Finset.sum_le_card_nsmul (s.filter (fun w5 => Y5WeightCondC3zero C w1 w5 w6)) f
            (Nat.choose (count C 5) (count C 5 / 2)) hle_pointwise
      _ ≤ 1 * Nat.choose (count C 5) (count C 5 / 2) := by
        exact Nat.mul_le_mul_right _ hcard
      _ = Nat.choose (count C 5) (count C 5 / 2) := by simp
  · rw [if_neg hregion]
    have hsum0 : (∑ w5 ∈ Finset.Icc 0 (count C 5),
        if Y5WeightCondC3zero C w1 w5 w6 then Nat.choose (count C 5) w5 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro w5 hw5
      by_cases hc : Y5WeightCondC3zero C w1 w5 w6
      · rw [if_pos hc]
        have hreg := Y5WeightCond_c3zero_imp_region C w1 w5 w6 hpar36 h3 hw1pos hw1le hw6le hc
        exact False.elim (hregion ⟨hreg.1, hreg.2⟩)
      · rw [if_neg hc]
    exact le_of_eq hsum0
end N4Code

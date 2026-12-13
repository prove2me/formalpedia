-- Prove2me | solution 1 for ElliottHalberstam.sum_range_eq_dft
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:16:10.400179+00:00
-- url     : https://prove2.me/submissions/9148390d-4e08-4201-9c02-22d70dfc2f02

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling
import Theorems.hex_a9.hex_d7.Thm_ElliottHalberstam_sum_stdAddChar_indicator

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]
theorem solution (v : ℕ → ℂ) {K : ℕ} (hK : K < P) :
    ∑ k ∈ range (K + 1), v k =
      ∑ t : ZMod P, ((∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P)))) / P) *
        ∑ k ∈ range P, v k * ZMod.stdAddChar (t * (k : ZMod P)) := by
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P)
  calc ∑ k ∈ range (K + 1), v k
      = ∑ k ∈ range P, v k * ((if k ≤ K then (P : ℂ) else 0) / P) := by
        have : ∀ k, v k * ((if k ≤ K then (P : ℂ) else 0) / P) = if k ≤ K then v k else 0 := by
          intro k; split_ifs <;> simp [hP]
        simp_rw [this]
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext k; simp only [mem_range, mem_filter]; omega
    _ = ∑ k ∈ range P, v k * ((∑ t : ZMod P,
          (∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P)))) *
            ZMod.stdAddChar (t * (k : ZMod P))) / P) :=
        sum_congr rfl fun k hk ↦ by rw [sum_stdAddChar_indicator (mem_range.1 hk) hK]
    _ = _ := by
        have h : ∀ k, v k * ((∑ t : ZMod P,
            (∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P)))) *
              ZMod.stdAddChar (t * (k : ZMod P))) / P) =
            ∑ t : ZMod P, ((∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P)))) / P) *
              (v k * ZMod.stdAddChar (t * (k : ZMod P))) := fun k ↦ by
          rw [sum_div, mul_sum]
          exact sum_congr rfl fun t _ ↦ by ring
        simp_rw [h]
        rw [sum_comm]
        exact sum_congr rfl fun t _ ↦ by rw [mul_sum]

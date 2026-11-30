-- Prove2me | solution 1 for PositivityTheory.HtPt.Kftwo.Biq.gauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:37:29.372806+00:00
-- url     : https://prove2.me/submissions/4399ac6b-f831-4113-a0aa-c8c69fa7e130

import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA
import Theorems.hex_7e.hex_1b.Thm_PositivityTheory_HtPt_Kftwo_Biq_int_of_integral
import Theorems.hex_d1.hex_89.Thm_PositivityTheory_HtPt_Kftwo_Biq_of_eq
import Theorems.hex_f5.hex_ab.Thm_PositivityTheory_HtPt_Kftwo_Biq_integral_map
import Theorems.hex_a1.hex_d0.Thm_PositivityTheory_HtPt_Kftwo_Biq_integral_i

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
open PositivityTheory.HtPt.Kftwo.Biq
variable {F : Type} [Field F] [CharZero F] {m : ℕ} (B : Biq F m)
namespace PositivityTheory.HtPt.Kftwo.Biq
theorem _root_.solution {u v : ℚ} (h : IsIntegral ℤ ((u : F) + v * B.i)) : (∃ n : ℤ, u = n) ∧ ∃ n : ℤ, v = n := by
  have h' := integral_map B.σ h
  simp only [map_add, map_mul, map_ratCast, B.σi] at h'
  obtain ⟨p, hp⟩ := int_of_integral (F := F) (q := 2 * u) (by
    refine of_eq (h.add h') ?_; push_cast; ring)
  obtain ⟨q, hq⟩ := int_of_integral (F := F) (q := 2 * v) (by
    refine of_eq ((h'.sub h).mul B.integral_i) ?_; push_cast; linear_combination (2 * v : F) * B.i_sq)
  obtain ⟨n, hn⟩ := int_of_integral (F := F) (q := u ^ 2 + v ^ 2) (by
    refine of_eq (h.mul h') ?_; push_cast; linear_combination (v : F) ^ 2 * B.i_sq)
  have e : p ^ 2 + q ^ 2 = 4 * n := by
    have : (p : ℚ) ^ 2 + q ^ 2 = 4 * n := by rw [← hp, ← hq, ← hn]; ring
    exact_mod_cast this
  have hpq : Even p ∧ Even q := by
    rcases Int.even_or_odd' p with ⟨s, rfl | rfl⟩ <;> rcases Int.even_or_odd' q with ⟨t, rfl | rfl⟩
    · simp
    · exfalso; have : 4 * (s ^ 2 + t ^ 2 + t - n) + 1 = 0 := by linear_combination e
      omega
    · exfalso; have : 4 * (s ^ 2 + t ^ 2 + s - n) + 1 = 0 := by linear_combination e
      omega
    · exfalso; have : 4 * (s ^ 2 + t ^ 2 + s + t - n) + 2 = 0 := by linear_combination e
      omega
  obtain ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩ := hpq
  push_cast at hp hq
  exact ⟨⟨s, by linarith⟩, t, by linarith⟩
end PositivityTheory.HtPt.Kftwo.Biq

-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.k_shift_span_sharp_attained
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:46:36.863127+00:00
-- url     : https://prove2.me/submissions/7ede4989-d8a0-4b03-8300-528c08d9b4a4

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP
import Theorems.hex_8b.hex_a9.Thm_PhoenixPeakSensitivityV2_iabs_of_nonneg
import Theorems.hex_50.hex_dc.Thm_PhoenixPeakSensitivityV2_windowSum_const
import Theorems.hex_63.hex_98.Thm_PhoenixPeakSensitivityV2_window_sum_shift_k_telescope

open PhoenixPeakSensitivityV2

theorem solution (lo hi : Int) (hle : lo ≤ hi) (t W k : Nat) (hk : k ≤ W) :
    ∃ p : Nat → Int, (∀ i, lo ≤ p i ∧ p i ≤ hi) ∧
      iabs (windowSum p (t + k) W - windowSum p t W) = (k : Int) * (hi - lo) := by
  let p : Nat → Int := fun i => if i < t + W then lo else hi
  refine ⟨p, ?_, ?_⟩
  · intro i; dsimp only [p]; split <;> omega
  · rw [window_sum_shift_k_telescope]
    have hHi : windowSum p (t + W) k = (k : Int) * hi := by
      apply windowSum_const p (t + W) k hi
      intro i h1 _
      dsimp only [p]
      have hlt : ¬ (i < t + W) := by omega
      simp [hlt]
    have hLo : windowSum p t k = (k : Int) * lo := by
      apply windowSum_const p t k lo
      intro i _ h2
      dsimp only [p]
      have hlt : i < t + W := by omega
      simp [hlt]
    rw [hHi, hLo]
    have hfac : (k : Int) * hi - (k : Int) * lo = (k : Int) * (hi - lo) := by grind
    rw [hfac]
    have hnn : 0 ≤ (k : Int) * (hi - lo) := Int.mul_nonneg (Int.natCast_nonneg k) (by omega)
    exact iabs_of_nonneg hnn

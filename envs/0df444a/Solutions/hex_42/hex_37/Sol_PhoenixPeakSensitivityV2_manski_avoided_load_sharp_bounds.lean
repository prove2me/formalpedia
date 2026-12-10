-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.manski_avoided_load_sharp_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:49:28.582845+00:00
-- url     : https://prove2.me/submissions/4e3ef63f-5e99-462b-8ea1-b6bd195466e8

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP
import Theorems.hex_d1.hex_6f.Thm_PhoenixPeakSensitivityV2_window_envelope_attained
import Theorems.hex_2a.hex_d5.Thm_PhoenixPeakSensitivityV2_window_envelope_contains

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (refSum epsLo epsHi : Int)
    (t0 W Δ : Nat) (helo : 0 ≤ epsLo) (hehi : 0 ≤ epsHi) :
    (∀ cf : Int, ∀ idx : Nat,
      refSum - epsLo ≤ cf → cf ≤ refSum + epsHi → t0 - Δ ≤ idx → idx ≤ t0 + Δ →
      refSum - epsLo - windowMaxOverRadius p t0 W Δ ≤ cf - windowSum p idx W ∧
      cf - windowSum p idx W ≤ refSum + epsHi - windowMinOverRadius p t0 W Δ) ∧
    (∃ cf : Int, ∃ idx : Nat,
      refSum - epsLo ≤ cf ∧ cf ≤ refSum + epsHi ∧ t0 - Δ ≤ idx ∧ idx ≤ t0 + Δ ∧
      cf - windowSum p idx W = refSum - epsLo - windowMaxOverRadius p t0 W Δ) ∧
    (∃ cf : Int, ∃ idx : Nat,
      refSum - epsLo ≤ cf ∧ cf ≤ refSum + epsHi ∧ t0 - Δ ≤ idx ∧ idx ≤ t0 + Δ ∧
      cf - windowSum p idx W = refSum + epsHi - windowMinOverRadius p t0 W Δ) := by
  rcases window_envelope_attained p t0 W Δ with ⟨⟨iMax, hM1, hM2, hMeq⟩, ⟨iMin, hm1, hm2, hmeq⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro cf idx h1 h2 h3 h4
    have hbr := window_envelope_contains p t0 W Δ idx h3 h4
    omega
  · exact ⟨refSum - epsLo, iMax, by omega, by omega, hM1, hM2, by omega⟩
  · exact ⟨refSum + epsHi, iMin, by omega, by omega, hm1, hm2, by omega⟩

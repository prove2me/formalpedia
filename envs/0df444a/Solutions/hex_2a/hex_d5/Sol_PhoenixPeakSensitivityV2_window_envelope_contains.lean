-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.window_envelope_contains
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:48:49.292189+00:00
-- url     : https://prove2.me/submissions/1ea52583-3bd7-4712-a1b8-6ebbad76cc4d

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (t0 W Δ idx : Nat)
    (hlo : t0 - Δ ≤ idx) (hhi : idx ≤ t0 + Δ) :
    windowMinOverRadius p t0 W Δ ≤ windowSum p idx W ∧
    windowSum p idx W ≤ windowMaxOverRadius p t0 W Δ := by
  induction Δ with
  | zero =>
    have heq : idx = t0 := by omega
    subst heq
    simp [windowMinOverRadius, windowMaxOverRadius]
  | succ Δ ih =>
    simp only [windowMinOverRadius, windowMaxOverRadius]
    by_cases hleft : idx = t0 - (Δ + 1)
    · subst hleft; omega
    · by_cases hright : idx = t0 + (Δ + 1)
      · subst hright; omega
      · have hinner := ih (by omega) (by omega)
        omega

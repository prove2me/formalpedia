-- Prove2me | solution 1 for QuaternionicChiralZeno.thm17_k2_window_phase_transition_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:56:45.183488+00:00
-- url     : https://prove2.me/submissions/80b029dd-379f-46e5-b49c-eab712cd3e19

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2
import Theorems.hex_b2.hex_2c.Thm_QuaternionicChiralZeno_sq_nonneg

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (g : Int) (hg : 1 ≤ g) :
    (2 * g + 1) * (2 * g + 1) * (2 * g + 1) - 4 * (g - 1) * (g - 1) * (2 * g + 3)
      = 16 * g * g + 22 * g - 11 ∧
    0 < 16 * g * g + 22 * g - 11 := by
  refine ⟨by grind, ?_⟩
  have h0 : 0 ≤ (g - 1) * (g - 1) := sq_nonneg (g - 1)
  have h1 : 16 * g * g + 22 * g - 11 = 16 * ((g - 1) * (g - 1)) + 54 * g - 27 := by grind
  omega

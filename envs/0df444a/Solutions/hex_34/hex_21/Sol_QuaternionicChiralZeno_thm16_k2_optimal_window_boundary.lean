-- Prove2me | solution 1 for QuaternionicChiralZeno.thm16_k2_optimal_window_boundary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:56:27.554893+00:00
-- url     : https://prove2.me/submissions/b8dad991-bbcd-4ab4-8a1d-869c6c4123d8

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2
import Theorems.hex_b6.hex_56.Thm_QuaternionicChiralZeno_thm05_pauli_moore_cubic_exact

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (g h : Int) :
    pauliMooreDet 1 1 g (4 * h) 0 0 0 =
      128 * ((2 * g + 1) * (2 * g + 1) * (2 * g + 1) - 4 * (g - 1) * (g - 1) * (2 * g + 3) * h * h) := by
  rw [thm05_pauli_moore_cubic_exact]
  simp only [pauliC3, pauliC2, pauliC1, pauliC0]
  grind

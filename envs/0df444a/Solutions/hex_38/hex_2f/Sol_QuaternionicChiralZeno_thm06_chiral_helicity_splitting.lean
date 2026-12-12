-- Prove2me | solution 1 for QuaternionicChiralZeno.thm06_chiral_helicity_splitting
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:53:31.109498+00:00
-- url     : https://prove2.me/submissions/7f85b77c-0265-482d-8b2a-f551b8351018

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2
import Theorems.hex_b6.hex_56.Thm_QuaternionicChiralZeno_thm05_pauli_moore_cubic_exact

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (gx gy gz hx hy hz k : Int) :
    pauliMooreDet gx gy gz hx hy hz k - pauliMooreDet gx gy gz (-hx) (-hy) (-hz) k =
      -128 * (gx - gy) * (gy - gz) * (gz - gx) * hx * hy * hz := by
  rw [thm05_pauli_moore_cubic_exact, thm05_pauli_moore_cubic_exact]
  simp only [pauliC3, pauliC2, pauliC1, pauliC0]
  grind

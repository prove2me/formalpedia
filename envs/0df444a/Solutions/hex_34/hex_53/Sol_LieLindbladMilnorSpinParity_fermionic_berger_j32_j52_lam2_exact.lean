-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.fermionic_berger_j32_j52_lam2_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:09:44.598665+00:00
-- url     : https://prove2.me/submissions/7c311ff1-dbe2-4a95-ac8e-c6743340208d

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem solution (k : Int) :
    (casimirMilnorHom 4 2 k 1 = 144 * k * k - 1072 * k + 275) ∧
    (casimirMilnorHom 6 2 k 1 = 144 * k * k - 2352 * k + 595) := by
  unfold casimirMilnorHom
  refine ⟨by grind, by grind⟩

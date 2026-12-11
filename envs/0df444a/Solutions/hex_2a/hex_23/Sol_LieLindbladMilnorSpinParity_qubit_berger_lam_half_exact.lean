-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.qubit_berger_lam_half_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:11:07.91538+00:00
-- url     : https://prove2.me/submissions/eca09196-cc51-437d-a85e-69410c9db43b

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem solution (p : Int) :
    qubitCubicHom 2 2 1 p 2 = 8 * (p - 8) * (p * p - 18 * p + 64) := by
  unfold qubitCubicHom
  grind

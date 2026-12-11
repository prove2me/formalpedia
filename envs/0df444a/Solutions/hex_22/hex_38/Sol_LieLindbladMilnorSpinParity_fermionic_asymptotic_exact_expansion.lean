-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.fermionic_asymptotic_exact_expansion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:09:27.608198+00:00
-- url     : https://prove2.me/submissions/30159ea7-6252-4830-ba74-ed063c8a77fe

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem solution (d lam u : Int) :
    casimirMilnorHom d lam u (2 * lam) =
      (-8 * (d * d * u - (d * d + 2))) * lam * lam * lam * lam * lam
      + (8 * (u + 1) * (u - 2)) * lam * lam * lam * lam
      - (8 * (u - 1)) * lam * lam * lam
      + (4 * (u * u - 1)) * lam * lam := by
  unfold casimirMilnorHom
  grind

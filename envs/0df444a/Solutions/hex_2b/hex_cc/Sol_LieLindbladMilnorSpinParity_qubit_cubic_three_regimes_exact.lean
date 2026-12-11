-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.qubit_cubic_three_regimes_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:10:34.80335+00:00
-- url     : https://prove2.me/submissions/124af35c-7163-4546-9664-87e6e9fbad40

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem solution (w1 w2 lam k : Int) :
    (qubitCubic 1 1 1 k = (2 * k - 3) * (k - 3) * (k - 3)) ∧
    (qubitCubic 1 1 lam k = (k - (2 * lam + 1)) *
      (2 * lam * k * k - (2 * lam * lam + 6 * lam + 1) * k + (2 * lam + 1) * (2 * lam + 1))) ∧
    (qubitCubic w1 w2 0 k = -(w1 * w2) * (w1 * w2) * (k - w1) * (k - w2)) := by
  unfold qubitCubic
  refine ⟨by grind, by grind, by grind⟩

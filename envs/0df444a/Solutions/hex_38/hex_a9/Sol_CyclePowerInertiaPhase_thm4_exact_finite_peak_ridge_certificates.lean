-- Prove2me | solution 1 for CyclePowerInertiaPhase.thm4_exact_finite_peak_ridge_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:28:58.53282+00:00
-- url     : https://prove2.me/submissions/5eee215b-1f97-46fe-928a-84dcf35c2bd8

import Definitions.hex_a3.hex_28.Def_CyclePowerInertiaPhaseCore_8VF9AH

open CyclePowerInertiaPhase

theorem solution :
    checkPeakRidgeTriple 2 3 = true ∧
    checkPeakRidgeTriple 3 1 = true ∧
    checkPeakRidgeTriple 3 2 = true ∧
    checkPeakRidgeTriple 4 2 = true ∧
    checkPeakRidgeTriple 5 3 = true ∧
    checkPeakRidgeTriple 5 5 = true ∧
    checkPeakRidgeTriple 6 4 = true := by
  decide

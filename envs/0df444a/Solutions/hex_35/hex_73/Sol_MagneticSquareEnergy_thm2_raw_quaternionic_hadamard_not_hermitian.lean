-- Prove2me | solution 1 for MagneticSquareEnergy.thm2_raw_quaternionic_hadamard_not_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:35:03.726695+00:00
-- url     : https://prove2.me/submissions/bee434b6-070e-4d6b-84a3-6f7a812ea165

import Definitions.hex_13.hex_55.Def_MagneticSquareEnergyCore_8QER27

open MagneticSquareEnergy MagneticSquareEnergy.ZQuat

theorem solution :
    let qi : ZQuat := ⟨0, 1, 0, 0⟩
    let qj : ZQuat := ⟨0, 0, 1, 0⟩
    let qk : ZQuat := ⟨0, 0, 0, 1⟩
    ZQuat.mul qi qj = qk ∧
    ZQuat.mul (ZQuat.conj qi) (ZQuat.conj qj) = qk ∧
    ZQuat.mul (ZQuat.conj qi) (ZQuat.conj qj) ≠ ZQuat.conj (ZQuat.mul qi qj) := by
  decide

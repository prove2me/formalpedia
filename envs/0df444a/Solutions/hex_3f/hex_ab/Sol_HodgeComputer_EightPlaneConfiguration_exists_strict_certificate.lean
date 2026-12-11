-- Prove2me | solution 1 for HodgeComputer.EightPlaneConfiguration.exists_strict_certificate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @karlmpac
-- created : 2026-12-11T13:51:40.071613+00:00
-- url     : https://prove2.me/submissions/aa41caa3-cf76-46d1-9328-0cac7271b413
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_21.hex_79.Thm_HodgeComputer_EightPlaneConfiguration_exists_defect_certificate
import Theorems.hex_75.hex_2c.Thm_HodgeComputer_strict_of_defect_certificate
import Theorems.hex_13.hex_6c.Thm_HodgeComputer_EightPlaneConfiguration_F_homogeneous
import Theorems.hex_b0.hex_e7.Thm_HodgeComputer_EightPlaneConfiguration_F_ne_zero
import Definitions.hex_68.hex_34.Def_HodgeComputerEightPlaneConfiguration
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_ad.hex_bd.Def_DiamondCertificate
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

open HodgeComputer HodgeComputer.EightPlaneConfiguration MvPolynomial

-- The ambient dimension of the eight-plane instance is the literal `5`.
set_option allowUnsafeReducibility true
attribute [reducible] HodgeComputer.EightPlaneConfiguration.n

theorem solution :
    ∃ (Δ : AmbientPoly n) (M : Fin 6 → AmbientPoly n),
      Δ ≠ 0 ∧ Δ.IsHomogeneous Δ.totalDegree ∧ IsRelPrime F Δ ∧
      (∀ i, (M i).IsHomogeneous (Δ.totalDegree + 1)) ∧
      directional F M = A * Δ ∧
      divergenceNumerator Δ M = 0 := by
  obtain ⟨S, W, hS0, hSh, hScop, hWh, hdef⟩ :=
    HodgeComputer.EightPlaneConfiguration.exists_defect_certificate
  exact HodgeComputer.strict_of_defect_certificate
    F A S W S.totalDegree
    HodgeComputer.EightPlaneConfiguration.F_ne_zero
    HodgeComputer.EightPlaneConfiguration.F_homogeneous
    hS0 hSh hScop hWh hdef

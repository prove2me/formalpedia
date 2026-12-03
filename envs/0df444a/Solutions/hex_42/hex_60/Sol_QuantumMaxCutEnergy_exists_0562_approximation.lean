-- Prove2me | solution 1 for QuantumMaxCutEnergy.exists_0562_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:20:29.460878+00:00
-- url     : https://prove2.me/submissions/57ad2005-15b6-4f27-ae87-a9c5a4a83526

import Mathlib
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Theorems.hex_4d.hex_77.Thm_QuantumMaxCutEnergy_exists_0595_approximation

set_option autoImplicit false

open QuantumMaxCutEnergy

theorem solution :
    ∃ A : QuantumMaxCutEnergy.Algorithm,
      QuantumMaxCutEnergy.PolynomialTime A ∧
      QuantumMaxCutEnergy.ApproximationRatio A (0.562 : ℝ) := by
  obtain ⟨A, htime, hratio⟩ := QuantumMaxCutEnergy.exists_0595_approximation
  refine ⟨A, htime, ?_⟩
  intro G
  obtain ⟨hsound, havg⟩ := hratio G
  have hopt : 0 ≤ optimum G := by
    have hr := hsound (fun _ => false)
    have hn : (0 : ℝ) ≤
        (A.run G (List.ofFn (fun _ : Fin (randomBits A G) => false)) : ℝ) := by
      positivity
    exact hn.trans hr
  exact ⟨hsound,
    (mul_le_mul_of_nonneg_right (by norm_num : (0.562 : ℝ) ≤ 0.595) hopt).trans havg⟩

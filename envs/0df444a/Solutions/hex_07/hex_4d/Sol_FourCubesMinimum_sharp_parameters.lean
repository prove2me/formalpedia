-- Prove2me | solution 1 for FourCubesMinimum.sharp_parameters
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:18:30.125402+00:00
-- url     : https://prove2.me/submissions/6374dc20-0f27-41e8-9053-6c0ed8d0d01e

import Theorems.hex_06.hex_9d.Thm_FourCubesStatement_sharp_parameters
import Theorems.hex_04.hex_e0.Thm_TauCeti_tendsto_primeCount_univ_atTop
import Theorems.hex_54.hex_98.Thm_NumberField_Chebotarev_hasNaturalDensity_frobeniusPrimeSet

set_option autoImplicit false

open NumberField.Chebotarev

/-- Use the two upstream theorems already proved in the v4.33.1 environment. -/
theorem solution : FourCubesStatement.SharpParameters := by
  letI : DensityInputs ℚ := by
    refine ⟨TauCeti.tendsto_primeCount_univ_atTop ℚ, ?_⟩
    intro L _ _ _ _ C
    exact hasNaturalDensity_frobeniusPrimeSet (K := ℚ) (L := L) C
  exact FourCubesStatement.sharp_parameters

#print axioms solution

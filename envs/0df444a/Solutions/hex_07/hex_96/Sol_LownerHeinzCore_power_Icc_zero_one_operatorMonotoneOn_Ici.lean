-- Prove2me | solution 1 for LownerHeinzCore.power_Icc_zero_one_operatorMonotoneOn_Ici
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:42:48.666849+00:00
-- url     : https://prove2.me/submissions/a550f452-499a-429c-9a86-24df66b29f5c

import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
import Definitions.hex_3f.hex_98.Def_Quantum_TraceInequality_LownerHeinz_RpowZeroOne
import Theorems.hex_b1.hex_c8.Thm_LownerHeinzCore_cfcR_ratio_add_le_cfcR_ratio_add_of_le
import Theorems.hex_84.hex_fe.Thm_LownerHeinzCore_nonneg_of_spectrum_subset_Ici

attribute [local gcongr] LownerHeinzCore.cfcR_ratio_add_le_cfcR_ratio_add_of_le

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial (𝓐)]
namespace LownerHeinzCore
theorem _root_.solution : ∀ p ∈ Set.Icc (0 : ℝ) 1,
    OperatorMonotoneOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x ↦ x ^ p) := by
  intro p hp
  dsimp [OperatorMonotoneOn]
  intro A B hA_sa hB_sa hBA hspA hspB
  have hA0 : 0 ≤ A := nonneg_of_spectrum_subset_Ici hA_sa hspA
  have hB0 : 0 ≤ B := nonneg_of_spectrum_subset_Ici hB_sa hspB
  have hA : cfcR (fun x : ℝ ↦ x ^ p) A = A ^ p := by
    simpa [cfcR] using
      (CFC.rpow_eq_cfc_real (A := 𝓐) (a := A) (y := p) (ha := hA0)).symm
  have hB : cfcR (fun x : ℝ ↦ x ^ p) B = B ^ p := by
    simpa [cfcR] using
      (CFC.rpow_eq_cfc_real (A := 𝓐) (a := B) (y := p) (ha := hB0)).symm
  simpa [hA, hB] using (CFC.rpow_le_rpow (A := 𝓐) hp hBA)
end LownerHeinzCore

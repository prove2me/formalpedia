-- Prove2me | solution 1 for LownerHeinzCore.one_div_operatorAntitoneOn_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:39:57.079044+00:00
-- url     : https://prove2.me/submissions/c8d36bbb-0b6d-4701-a4f6-77c1fb0ebb6f

import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
import Theorems.hex_84.hex_fe.Thm_LownerHeinzCore_nonneg_of_spectrum_subset_Ici

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial 𝓐] [NonnegSpectrumClass ℝ 𝓐]
namespace LownerHeinzCore
theorem _root_.solution :
    OperatorAntitoneOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ 1 / x) := by
  dsimp [OperatorAntitoneOn]
  intro A B hA_sa hB_sa BA As Bs
  let f : ℝ → ℝ := fun x ↦ x
  have B_nonneg : 0 ≤ B :=
    nonneg_of_spectrum_subset_Ici hB_sa (Bs.trans Set.Ioi_subset_Ici_self)
  have hA_ne0 : ∀ x ∈ spectrum ℝ A, f x ≠ 0 := by
    intro x hx
    exact ne_of_gt (As hx)
  have hB_ne0 : ∀ x ∈ spectrum ℝ B, f x ≠ 0 := by
    intro x hx
    exact ne_of_gt (Bs hx)
  let uA : (𝓐)ˣ :=
    cfcUnits (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint) f A hA_ne0 (ha := hA_sa)
  let uB : (𝓐)ˣ :=
    cfcUnits (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint) f B hB_ne0 (ha := hB_sa)
  have huA_val : (uA : 𝓐) = A := by
    simp [uA, cfcUnits, f, cfc_id' (R := ℝ) (a := A) (ha := hA_sa)]
  have huB_val : (uB : 𝓐) = B := by
    simp [uB, cfcUnits, f, cfc_id' (R := ℝ) (a := B) (ha := hB_sa)]
  have huB_nonneg : 0 ≤ (uB : 𝓐) := by
    simpa [huB_val] using B_nonneg
  have hub_le_hua : (uB : 𝓐) ≤ (uA : 𝓐) := by
    simpa [huA_val, huB_val] using BA
  have hinv : (↑uA⁻¹ : 𝓐) ≤ (↑uB⁻¹ : 𝓐) := by
    simpa using
      (CStarAlgebra.inv_le_inv (A := 𝓐) (a := uB) (b := uA) huB_nonneg hub_le_hua)
  -- convert the inverse inequality back to the desired `cfcR` inequality
  simpa [uA, uB, cfcUnits, cfcR, f, one_div] using hinv
end LownerHeinzCore

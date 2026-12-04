-- Prove2me | solution 1 for GlobalTheory.WittStart.constantCoeff_op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:31:43.671245+00:00
-- url     : https://prove2.me/submissions/e8151e70-40e1-4cbc-8802-fde6743b9928

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_24.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawLinearCoeffAdditiveStatement
import Definitions.hex_90.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CoeffSingleLawAdd
import Definitions.hex_73.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCob1WittLiftModP
import Theorems.hex_2b.hex_3c.Thm_GlobalTheory_WittStart_constantCoeff_subst0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WittStart
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.WittStart
theorem _root_.solution {τ : Type} {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R}
    (hμ0 : ∀ i, constantCoeff (μ i) = 0) (u v : Fin d → MvPowerSeries τ R)
    (hu : ∀ i, constantCoeff (u i) = 0) (hv : ∀ i, constantCoeff (v i) = 0) (i : Fin d) :
    constantCoeff (op μ u v i) = 0 := by
  unfold op at2
  rw [constantCoeff_subst0 (fun s => by cases s with | inl s => exact hu s | inr s => exact hv s)]
  exact hμ0 i
end GlobalTheory.WittStart

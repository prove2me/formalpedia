-- Prove2me | solution 1 for GlobalTheory.JR.UnitChar.bddPow_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:00:39.345222+00:00
-- url     : https://prove2.me/submissions/ef17b3a2-e0f3-408b-9efc-692d967ac8e0

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitChar
variable {E : Type} [NontriviallyNormedField E] [StarRing E]
namespace GlobalTheory.JR.UnitChar
theorem _root_.solution {r : ℕ} (hstar : ∀ y : E, ‖star y‖ = ‖y‖) {g : unitaryGroup (Fin r) E} (hg : BddPow g) :
    BddPow g⁻¹ := by
  obtain ⟨B, hB⟩ := hg
  refine ⟨B, fun n i j => ?_⟩
  rw [inv_pow]
  change ‖(star ((g ^ n : unitaryGroup (Fin r) E) : Matrix (Fin r) (Fin r) E)) i j‖ ≤ B
  rw [Matrix.star_apply, hstar]
  exact hB n j i
end GlobalTheory.JR.UnitChar

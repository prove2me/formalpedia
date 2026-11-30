-- Prove2me | solution 1 for GlobalTheory.MeanDual.hasFDerivAt_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:09:58.207223+00:00
-- url     : https://prove2.me/submissions/cfe6d85a-70cd-4f7c-8c8f-ebc2fb7229c9

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_53.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetMatrixSandwichLinearMapStatement
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeTraceDualAndTraceDualTraceDualStatement
import Definitions.hex_da.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTransposeStatement
import Definitions.hex_7d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLattice
import Theorems.hex_85.hex_a2.Thm_GlobalTheory_MeanDual_hasFDerivAt_matrix_inv_of_det_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
open GlobalTheory GlobalTheory.MeanDual
namespace GlobalTheory.MeanDual
theorem _root_.solution {j : ℕ} (A : Fin j → Fin j → ℂ) (hA : (Matrix.of A).det ≠ 0) :
    ∃ L : (Fin j → Fin j → ℂ) →L[ℝ] (Fin j → Fin j → ℂ),
      (∀ h, Matrix.of (L h) = -(Matrix.of A)⁻¹ * Matrix.of h * (Matrix.of A)⁻¹) ∧
      HasFDerivAt (fun (x : Fin j → Fin j → ℂ) a b => (Matrix.of x)⁻¹ a b) L A :=
  hasFDerivAt_matrix_inv_of_det_ne_zero (Matrix.of A) hA
end GlobalTheory.MeanDual

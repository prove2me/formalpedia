-- Prove2me | solution 1 for GlobalTheory.ThA.TorusElt.conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:56:57.250142+00:00
-- url     : https://prove2.me/submissions/8e51e224-4105-455f-91ab-0a51e81c4993

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTorusElementProperties
import Theorems.hex_9f.hex_ff.Thm_GlobalTheory_ThA_TorusElt_aT_eq
import Theorems.hex_63.hex_ac.Thm_GlobalTheory_ThA_TorusElt_aT_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusElt
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
noncomputable section
variable {k r : ℕ} {α : ℂ}
namespace GlobalTheory.ThA.TorusElt
theorem _root_.solution (hα : α ≠ 0) (n : B.Mat k r) (i j : Fin (2 * r + k + 1)) :
    (aT k r α * n * (aT k r α)⁻¹) i j = dg k r α i * n i j * (dg k r α j)⁻¹ := by
  rw [aT_inv hα, aT_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]
end GlobalTheory.ThA.TorusElt

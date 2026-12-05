-- Prove2me | solution 1 for GlobalTheory.JSW.RapidCoef.continuous_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:50:03.183087+00:00
-- url     : https://prove2.me/submissions/6783d9c2-5d13-4028-9261-7371caf71498

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_81.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RapidlyDecreasingKernelMulAdjointConjCoefficient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSW
open GlobalTheory.JSW.RapidCoef
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.JSW.RapidCoef
theorem _root_.solution (M : Matrix (Fin a) (Fin a) (Cinf E)) :
    Continuous fun q : Lie E a × Lie E a => toL (Matrix.of q.1 * M * Matrix.of q.2) := by
  change Continuous fun q : Matrix (Fin a) (Fin a) (Cinf E) × Matrix (Fin a) (Fin a) (Cinf E) => q.1 * M * q.2
  fun_prop
end GlobalTheory.JSW.RapidCoef

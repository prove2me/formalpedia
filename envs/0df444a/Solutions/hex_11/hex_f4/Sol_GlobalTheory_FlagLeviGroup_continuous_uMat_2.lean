-- Prove2me | solution 2 for GlobalTheory.FlagLeviGroup.continuous_uMat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:47:38.434493+00:00
-- url     : https://prove2.me/submissions/89d69e7b-ef11-41d9-84ca-471f5f7a0ae3

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagLeviGroup
variable {n : ℕ} {ε : Fin n → Bool}
theorem solution : Continuous (fun g : Formalism.REAL.UJ ε => uMat g) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)

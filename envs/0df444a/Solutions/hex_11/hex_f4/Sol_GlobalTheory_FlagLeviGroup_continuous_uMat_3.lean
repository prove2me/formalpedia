-- Prove2me | solution 3 for GlobalTheory.FlagLeviGroup.continuous_uMat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:22:53.465937+00:00
-- url     : https://prove2.me/submissions/3d5d4f5d-9c5f-4f72-9457-4d331abb5601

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Formalism.REAL.UJ; try unfold uMat; first | fun_prop | continuity | measurability | simp_all | aesop)

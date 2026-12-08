-- Prove2me | solution 2 for GlobalTheory.IwDelta.measurable_layerProd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:34:43.871138+00:00
-- url     : https://prove2.me/submissions/94b810b5-4de1-45f6-b0ec-3347afe4e22a

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableFlagLocalSizesUnitary
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GradedPieceSizesUnipotentLeviCompactMove
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
open GlobalTheory GlobalTheory.IwDelta
variable {n : ℕ}
theorem solution {a : ℕ} (j : Fin a → ℕ) :
    Measurable fun τ : Fin a → ℝ => layerProd n 1 j τ id := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold layerProd; first | fun_prop | continuity | measurability | simp_all | aesop)

-- Prove2me | solution 2 for GlobalTheory.OrbitTerm.of_oneInf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:19:53.274701+00:00
-- url     : https://prove2.me/submissions/6b612605-8dfe-4e1c-9d4e-1f726845de96

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.OrbitTerm
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
theorem solution (w : InfinitePlace E) : Matrix.of (oneInf E j w) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

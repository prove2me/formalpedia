-- Prove2me | solution 2 for GlobalTheory.Amp.RootMove.continuous_lr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:55:14.339565+00:00
-- url     : https://prove2.me/submissions/3fe7f1b8-d7a7-4324-bd17-6efbb403e8aa

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RootMove
variable {k r : ℕ}
open MeasureTheory Matrix
open scoped ENNReal
variable {k r : ℕ}
theorem solution (a b : _root_.Formalism.MainNotions.S.MatKR k r) :
    Continuous (_root_.GlobalTheory.Amp.RootMove.lr a b) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)

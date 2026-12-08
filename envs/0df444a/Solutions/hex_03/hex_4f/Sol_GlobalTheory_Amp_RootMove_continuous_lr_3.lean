-- Prove2me | solution 3 for GlobalTheory.Amp.RootMove.continuous_lr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:44:05.057412+00:00
-- url     : https://prove2.me/submissions/ed63215f-eaf9-4944-ae63-3276140e857b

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold _root_.GlobalTheory.Amp.RootMove.lr; first | fun_prop | continuity | measurability | simp_all | aesop)

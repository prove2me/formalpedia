-- Prove2me | solution 2 for GlobalTheory.CircleArc.continuous_par
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:06:11.341177+00:00
-- url     : https://prove2.me/submissions/3ba099d5-e1a0-4fe9-926d-66cbd8f646cb

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_d3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RotationInvariantMeasureUnitCircleArc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Tube
open scoped InnerProductSpace ENNReal ComplexConjugate NNReal
noncomputable section
open GlobalTheory GlobalTheory.CircleArc
attribute [local instance] GlobalTheory.CircleArc.factTwoPiPos
theorem solution : Continuous par := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold par; first | fun_prop | continuity | measurability | simp_all | aesop)

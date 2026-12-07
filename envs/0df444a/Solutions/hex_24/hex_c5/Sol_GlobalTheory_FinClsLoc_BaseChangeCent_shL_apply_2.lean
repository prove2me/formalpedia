-- Prove2me | solution 2 for GlobalTheory.FinClsLoc.BaseChangeCent.shL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:36:32.721163+00:00
-- url     : https://prove2.me/submissions/f3811ba2-a90b-4da8-83b7-7e4ff9c54c50

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
import Definitions.hex_a6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFixedFieldEmbeddingInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb GlobalTheory.FinClsLoc
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FinClsLoc GlobalTheory.FinClsLoc.BaseChangeCent
variable {p : ℕ} [Fact p.Prime]
theorem solution (G : HTGroup p) (c : G.C) : shL G c = sh G c := by 
  rfl

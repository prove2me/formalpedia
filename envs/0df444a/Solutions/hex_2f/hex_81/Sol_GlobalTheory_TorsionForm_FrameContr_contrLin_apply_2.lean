-- Prove2me | solution 2 for GlobalTheory.TorsionForm.FrameContr.contrLin_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:21.130565+00:00
-- url     : https://prove2.me/submissions/3e928b02-0986-4104-9c14-859289cb1297

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameContr
open GlobalTheory.ExtFunctor
variable {m : ℕ}
theorem solution (k : Fin m) (w : Ext m) : contrLin k w = contr k w := by 
  rfl

-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FrameContr.contrLin_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:32:58.078127+00:00
-- url     : https://prove2.me/submissions/680bb0b4-2d3d-4cf9-9838-8ef910a6c0f8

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
namespace GlobalTheory.TorsionForm.FrameContr
theorem _root_.solution (k : Fin m) (w : Ext m) : contrLin k w = contr k w := rfl
end GlobalTheory.TorsionForm.FrameContr

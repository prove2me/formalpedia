-- Prove2me | solution 1 for GlobalTheory.HoweR.FactorAct.position_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:08:38.549529+00:00
-- url     : https://prove2.me/submissions/aa61a6fc-6b42-417c-8b77-fd7e1b5497c1

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_48.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyBlockUnitaryOfISupIntertwinerRangeStatement
import Definitions.hex_51.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGoodGlRepPiTensorActionAtFactorAndCommute

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.FactorAct
variable {T : Type} [Fintype T] [DecidableEq T] {V : T → Type} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]
namespace GlobalTheory.HoweR.FactorAct
theorem _root_.solution (f : ∀ i, V i) (w : T) (v : V w) : intersection_update_fsHerm_neg_one f w v = PiTensorProduct.tprod ℂ (Function.update f w v) := rfl
end GlobalTheory.HoweR.FactorAct

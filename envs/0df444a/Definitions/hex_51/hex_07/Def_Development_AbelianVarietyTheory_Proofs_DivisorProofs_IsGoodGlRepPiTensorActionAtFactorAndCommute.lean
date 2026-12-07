-- Prove2me | Definitions.hex_51.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGoodGlRepPiTensorActionAtFactorAndCommute
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGoodGlRepPiTensorActionAtFactorAndCommute
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:52:38.767084+00:00
-- url     : https://prove2.me/theorems/51078de2-b938-5296-911e-594cf502a781
-- title:
--   Is Good Gl Rep Pi Tensor Action At Factor And Commute
-- statement:
--   Definitions and structural lemmas for Is Good Gl Rep Pi Tensor Action At Factor And Commute, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGoodGlRepPiTensorActionAtFactorAndCommute.lean

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_48.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyBlockUnitaryOfISupIntertwinerRangeStatement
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
namespace GlobalTheory.HoweR.FactorAct
variable {T : Type} [Fintype T] [DecidableEq T] {V : T → Type} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]
def intersection_update_fsHerm_neg_one (f : ∀ i, V i) (w : T) : V w →ₗ[ℂ] ⨂[ℂ] i, V i := (PiTensorProduct.tprod ℂ (s := V)).toLinearMap f w
variable {p q : ℕ}
end GlobalTheory.HoweR.FactorAct
namespace GlobalTheory.HoweR
end GlobalTheory.HoweR
end



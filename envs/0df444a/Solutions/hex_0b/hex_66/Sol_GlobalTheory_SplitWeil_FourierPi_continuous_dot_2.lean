-- Prove2me | solution 2 for GlobalTheory.SplitWeil.FourierPi.continuous_dot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:47:39.97723+00:00
-- url     : https://prove2.me/submissions/f33f5765-eea4-4d4b-b96d-66717f59872b

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_7b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierTransformInversionLocalFieldPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.SplitWeil GlobalTheory.SplitWeil.FourierPi
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [DecidableEq n]
theorem solution : Continuous fun q : (n → k) × (n → k) => q.1 ⬝ᵥ q.2 := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)

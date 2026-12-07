-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.PW.res_E_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:00.795712+00:00
-- url     : https://prove2.me/submissions/8ca5c715-53e7-42af-a7eb-24807b736abe

import Definitions.hex_79.hex_75.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_StatementB
import Definitions.hex_f5.hex_0b.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_HomRelationHolds
import Definitions.hex_46.hex_cb.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_InvInt
import Definitions.hex_47.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_TypeInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.PW
open Finset Formalism.GM.DimensionMonotonicity Formalism.CountingSumsFrames
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {n : ℕ}
theorem solution (G : GlW K V n) (U : Submodule K V) (hU : G.Stable U) (a b : Fin n) (x : U) :
    (((res G U hU).E a b x : U) : V) = G.E a b (x : V) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)

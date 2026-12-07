-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.ColumnFamilies.qb_vecF_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:00.087293+00:00
-- url     : https://prove2.me/submissions/5777abc6-6293-43d1-8d14-4c30512e4830

import Definitions.hex_90.hex_1a.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_BCoreT
import Definitions.hex_0e.hex_ee.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_StatementA
import Definitions.hex_89.hex_be.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_QbIndepField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies
variable {n : ℕ}
variable [NeZero n]
theorem solution {M : GLMod n} (CF : ColFam M) (F : Type) [CommRing F] (x : qb_Idx CF) :
    qb_vecF CF F x = fun i => (CF.vec x.1 x.2.1 i : F) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)

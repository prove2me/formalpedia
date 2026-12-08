-- Prove2me | solution 2 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.mbRowEqv_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:49:04.335963+00:00
-- url     : https://prove2.me/submissions/42de1fc3-5829-48b0-b72e-a09ef3f51ded

import Definitions.hex_da.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_LiftMemHead
import Definitions.hex_99.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScaleB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {R : Type} [CommRing R] {r : ℕ}
theorem solution (Z D Dinv : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (h1 h2) (v : Fin (r + 1) → R) :
    mbRowEqv Z D Dinv h1 h2 (Submodule.Quotient.mk v) = Submodule.Quotient.mk (D.mulVec v) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

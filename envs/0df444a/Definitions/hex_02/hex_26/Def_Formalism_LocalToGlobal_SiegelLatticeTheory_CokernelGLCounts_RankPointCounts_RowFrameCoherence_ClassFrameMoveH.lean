-- Prove2me | Definitions.hex_02.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameMoveH
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameMoveH
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T18:12:30.460262+00:00
-- url     : https://prove2.me/theorems/0226a2a1-9164-5dde-8b0e-a5a6e66fc1a9
-- title:
--   Class Frame Move H
-- statement:
--   Definitions and structural lemmas for Class Frame Move H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameMoveH.lean

import Mathlib
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_d9.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SpanPreservation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
namespace Formalism.L2.SG.Pf.RowForm
namespace ClassFrameUnitaryMoves
variable {n r k : ℕ}
def wm (ε : Fin n → Bool) (wb : Fin k → Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => hJ ε (wb i) (M *ᵥ wb j)
variable {ε : Fin n → Bool}
section Fr
variable (F : PtRepPf.Fr ε r k)
end Fr
end ClassFrameUnitaryMoves
open ClassFrameUnitaryMoves
variable {D : Formalism.BasicNotions.D7} (X : HidaSetting D)
end Formalism.L2.SG.Pf.RowForm



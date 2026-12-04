-- Prove2me | Definitions.hex_75.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealPhaseFrames
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealPhaseFrames
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:08:58.793143+00:00
-- url     : https://prove2.me/theorems/75d78957-2650-5cf3-9693-853d6fc4c089
-- title:
--   Real Phase Frames
-- statement:
--   Definitions and structural lemmas for Real Phase Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RealPhaseFrames.lean

import Mathlib
import Definitions.hex_4b.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PointMatrixPhases
import Definitions.hex_09.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormRegularity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped ComplexConjugate
open Matrix
namespace Formalism.L2.SG.RealObj.RealPhaseFrames
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.HermitianBlockSpans Formalism.L2.SG.RealObj.RootCoordinateFrames Formalism.L2.SG.Pf.PointMatrixPhases
section Frame
variable {n r : ℕ} (ε : Fin n → Bool)
def frameMat (e fd : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (g : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  fun a c => Fin.lastCases (if a = Fin.last r then 1 else 0)
    (fun b => (if a = b.castSucc then 1 else 0) + hJ ε (fd b) ((g - 1) *ᵥ fam e z a)) c
end Frame
section Sums
variable {r : ℕ}
end Sums
section Main
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end Main
section Main2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end Main2
end Formalism.L2.SG.RealObj.RealPhaseFrames



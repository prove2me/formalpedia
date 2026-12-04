-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.frame_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:11:47.28858+00:00
-- url     : https://prove2.me/submissions/108e8d56-69f7-4fb1-a98a-1a60f37bab84

import Mathlib
import Definitions.hex_2e.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RootCoordinateFrames
import Definitions.hex_fd.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeftInverseThreeBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
theorem _root_.solution (Φ : Matrix (Fin n) ι ℂ) (K : Matrix ι (Fin n) ℂ) (M : Matrix ι ι ℂ) (hKΦ : K * Φ = 1) :
    (1 + Φ * (M - 1) * K - 1) * Φ * K = 1 + Φ * (M - 1) * K - 1 := by
  have e : (1 + Φ * (M - 1) * K - 1 : Matrix (Fin n) (Fin n) ℂ) = Φ * (M - 1) * K := by abel
  rw [e, Matrix.mul_assoc (Φ * (M - 1)) K Φ, hKΦ, Matrix.mul_one]
end Formalism.L2.SG.RealObj.ThreeBlockFrameInverses

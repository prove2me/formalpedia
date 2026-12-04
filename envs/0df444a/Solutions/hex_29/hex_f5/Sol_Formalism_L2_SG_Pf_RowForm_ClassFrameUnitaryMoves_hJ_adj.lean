-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves.hJ_adj
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T20:09:49.75448+00:00
-- url     : https://prove2.me/submissions/ccbf8010-dd59-475e-b108-b882b9bf03e2

import Mathlib
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_d9.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SpanPreservation
import Definitions.hex_02.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameMoveH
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves
variable {n r k : ℕ}
variable {ε : Fin n → Bool}
theorem solution (g : Formalism.REAL.UJ ε) (x y : Fin n → ℂ) :
    hJ ε x (uMat g *ᵥ y) = hJ ε (uMat g⁻¹ *ᵥ x) y := by
  have hm : Formalism.REAL.inUJ ε (uMat g⁻¹) := (g⁻¹).2
  have hk : (uMat g⁻¹)ᴴ * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * uMat g := by
    have h1 : uMat g⁻¹ * uMat g = 1 := by simp [uMat]
    calc (uMat g⁻¹)ᴴ * Formalism.REAL.Jm ε
        = (uMat g⁻¹)ᴴ * Formalism.REAL.Jm ε * (uMat g⁻¹ * uMat g) := by rw [h1, Matrix.mul_one]
      _ = ((uMat g⁻¹)ᴴ * Formalism.REAL.Jm ε * uMat g⁻¹) * uMat g := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hm]
  simp only [hJ]
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hk]

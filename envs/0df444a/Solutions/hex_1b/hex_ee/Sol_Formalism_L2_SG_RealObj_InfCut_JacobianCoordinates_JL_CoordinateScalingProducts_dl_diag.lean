-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts.dl_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:52:51.398161+00:00
-- url     : https://prove2.me/submissions/981010dd-d729-4d19-b668-313dfc4ab542

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_b2.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProdIccRange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts
open Formalism.L2.SG.RealObj
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts
theorem _root_.solution {r : ℕ} (c : Fin (r + 1) → ℂ) (l : ℕ) (hl : l ≤ r + 1) :
    Dl (Matrix.diagonal c) l = ∏ i : Fin l, c (Fin.castLE hl i) := by
  rw [Dl, dif_pos hl, Matrix.submatrix_diagonal _ _ (Fin.castLE_injective hl), Matrix.det_diagonal]
  rfl
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts

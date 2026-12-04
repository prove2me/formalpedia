-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.FR.fr_add_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:04:13.757705+00:00
-- url     : https://prove2.me/submissions/2d086544-eb31-46cc-96fe-920a55b22abb

import Mathlib
import Definitions.hex_d0.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FrameRow
import Definitions.hex_00.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXPS
import Definitions.hex_27.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PjFrameRow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.FR
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
variable {n : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.Pf.NcReal.JX.FR
theorem _root_.solution (x y y' : Fin n → ℂ) : hJ ε x (y + y') = hJ ε x y + hJ ε x y' := by
  unfold hJ
  rw [Matrix.mulVec_add, dotProduct_add]
end Formalism.L2.SG.Pf.NcReal.JX.FR

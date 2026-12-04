-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.FR.row_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:16:30.131708+00:00
-- url     : https://prove2.me/submissions/cc211eca-5783-42b1-b7da-348cf7d90ae5

import Mathlib
import Definitions.hex_d0.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FrameRow
import Definitions.hex_00.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXPS
import Definitions.hex_27.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PjFrameRow
import Theorems.hex_ab.hex_22.Thm_Formalism_L2_SG_Pf_NcReal_JX_FR_fr_smul_r
import Theorems.hex_21.hex_9d.Thm_Formalism_L2_SG_Pf_NcReal_JX_FR_fr_sum_r
import Theorems.hex_77.hex_a0.Thm_Formalism_L2_SG_Pf_NcReal_JX_FR_sv_decomp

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
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal.JX
  Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal.JX.FR
theorem _root_.solution (u w v) (g : Matrix (Fin X.B.I.n) (Fin X.B.I.n) ℂ) (x : Fin X.B.I.n → ℂ) (c : Fin (D.R.k + 1)) :
    hJ (X.B.I.ε v) x (g *ᵥ sv X w v c) = ∑ c', hJ (X.B.I.ε v) x (g *ᵥ sv X u v c') * Mco X u w v c' c := by
  rw [sv_decomp X u w v c, Matrix.mulVec_sum, fr_sum_r]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Matrix.mulVec_smul, fr_smul_r, mul_comm]
end Formalism.L2.SG.Pf.NcReal.JX.FR

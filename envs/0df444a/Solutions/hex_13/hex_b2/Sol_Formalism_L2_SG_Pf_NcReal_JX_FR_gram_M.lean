-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.FR.gram_M
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:16:27.275435+00:00
-- url     : https://prove2.me/submissions/db0f17a8-c907-4945-b109-51f7af477550

import Mathlib
import Definitions.hex_d0.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FrameRow
import Definitions.hex_00.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXPS
import Definitions.hex_27.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PjFrameRow
import Theorems.hex_ab.hex_22.Thm_Formalism_L2_SG_Pf_NcReal_JX_FR_fr_smul_r
import Theorems.hex_ff.hex_b4.Thm_Formalism_L2_SG_Pf_NcReal_JX_FR_fr_smul_l
import Theorems.hex_21.hex_9d.Thm_Formalism_L2_SG_Pf_NcReal_JX_FR_fr_sum_r
import Theorems.hex_b2.hex_65.Thm_Formalism_L2_SG_Pf_NcReal_JX_FR_fr_sum_l
import Theorems.hex_77.hex_a0.Thm_Formalism_L2_SG_Pf_NcReal_JX_FR_sv_decomp
import Theorems.hex_20.hex_b1.Thm_Formalism_L2_SG_Pf_NcReal_JX_FR_gram_sv
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext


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
theorem _root_.solution (u w v) : (Mco X u w v)ᴴ * Gu u * Mco X u w v = Gu w := by
  ext c d
  rw [← gram_sv X w v c d, sv_decomp X u w v c, sv_decomp X u w v d, fr_sum_l]
  simp_rw [fr_smul_l, fr_sum_r, fr_smul_r, gram_sv X u v]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun c' _ => ?_
  ring
end Formalism.L2.SG.Pf.NcReal.JX.FR

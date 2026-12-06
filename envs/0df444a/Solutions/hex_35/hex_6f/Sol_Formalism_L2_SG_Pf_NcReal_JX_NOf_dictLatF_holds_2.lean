-- Prove2me | solution 2 for Formalism.L2.SG.Pf.NcReal.JX.NOf.dictLatF_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:26:44.547848+00:00
-- url     : https://prove2.me/submissions/e7778097-575c-4ed7-88c7-03183213de4d

import Mathlib
import Definitions.hex_84.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemHermitianStandardLatticeIffPairingIntegral
import Definitions.hex_bb.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibLatCut
import Definitions.hex_d9.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_EmbVHomInjective
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Definitions.hex_3e.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibLatF
import Theorems.hex_59.hex_17.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatF_mul_mem_cancel
import Theorems.hex_29.hex_ed.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatF_aa_ne
import Theorems.hex_c5.hex_c2.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatF_gmap_symm
import Theorems.hex_fc.hex_f5.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatF_ex_shape
import Theorems.hex_61.hex_88.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatF_fa_shape
import Theorems.hex_c3.hex_05.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatF_Xinv
import Theorems.hex_3b.hex_22.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatF_rows_mem
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Alg LatF
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf
theorem _root_.solution : DictLatF := by
  intro D X u n hn hL
  refine ⟨fun b a _ => ex_shape hL b a, fun b => rows_mem hL b, fun b a => ?_⟩
  have hinv : (Xq X n)⁻¹ = Xq X n.symm := Matrix.inv_eq_left_inv (Xinv hn)
  show ((Xq X n)⁻¹ * Aq X n) b a ∈ _
  rw [hinv, Matrix.mul_apply]
  refine Submodule.sum_mem _ fun d _ => ?_
  exact mul_mem_cancel (aa_ne X d) (ex_shape (gmap_symm hL) b d) (fa_shape hL d a)
end Formalism.L2.SG.Pf.NcReal.JX.NOf

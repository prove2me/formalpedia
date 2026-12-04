-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.DualityBasisChange.h_int_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:05:45.901614+00:00
-- url     : https://prove2.me/submissions/493fd660-2346-4342-ab3c-7547e119cb19

import Mathlib
import Definitions.hex_db.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensEqZeroOfNotMem
import Definitions.hex_ea.hex_1b.Def_Lemmata_GeneralBFactThirdAltForm_Imports
import Definitions.hex_36.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NotIntDensOfSteps
import Theorems.hex_19.hex_83.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_h_zero_left
import Theorems.hex_4f.hex_04.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_h_smul_right
import Theorems.hex_74.hex_14.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_cj_mem_O
import Theorems.hex_3d.hex_70.Thm_Formalism_BasicNotions_SkeletonIndexLemmas_h_smul_left
import Theorems.hex_55.hex_16.Thm_Formalism_BasicNotions_SkeletonIndexLemmas_h_smul_right
import Theorems.hex_d4.hex_08.Thm_Formalism_HermitianLattices_Ext_L3_Cell_InI_zero
import Theorems.hex_92.hex_aa.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_add
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_ee.hex_4d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_zero
import Theorems.hex_79.hex_4a.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_zero
import Theorems.hex_8c.hex_3d.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_add
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_14.hex_47.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_add
import Theorems.hex_ef.hex_d5.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_add
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_03.hex_4f.Thm_Formalism_MainNotions_LocalModelPeriodLattices_cj_mem_O
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_90.hex_47.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_h_smul_right
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V]
namespace Formalism.L2.SG.Pf.Cnt.DualityBasisChange
theorem _root_.solution (H : Loc.HermSp M V) {ι : Type} (g : ι → V) (hG : ∀ a b, H.h (g b) (g a) ∈ M.L.O)
    {x y : V} (hx : x ∈ Submodule.span M.L.O (Set.range g)) (hy : y ∈ Submodule.span M.L.O (Set.range g)) :
    H.h x y ∈ M.L.O := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨a, rfl⟩ := hy; exact hG a b
    | zero => have := h_smul_right H 0 (g b) 0; rw [zero_smul, map_zero, zero_mul] at this; rw [this]; exact M.L.O.zero_mem
    | add y y' _ _ ih ih' =>
      rw [H.h_herm (y + y') (g b), H.h_add_left, map_add, ← H.h_herm y (g b), ← H.h_herm y' (g b)]
      exact M.L.O.add_mem ih ih'
    | smul c y _ ih =>
      rw [Subring.smul_def, h_smul_right]
      exact M.L.O.mul_mem (cj_mem_O _ c.2) ih
  | zero => rw [h_zero_left]; exact M.L.O.zero_mem
  | add x x' _ _ ih ih' => rw [H.h_add_left]; exact M.L.O.add_mem ih ih'
  | smul c x _ ih => rw [Subring.smul_def, H.h_smul_left]; exact M.L.O.mul_mem c.2 ih
end Formalism.L2.SG.Pf.Cnt.DualityBasisChange

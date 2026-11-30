-- Prove2me | solution 1 for Comp.HideOrRun.hr_live_limit_sure_not_almost_sure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:34:59.401061+00:00
-- url     : https://prove2.me/submissions/c86d90d2-2581-4300-9f3f-878b1c760483

import Definitions.hex_60.hex_52.Def_Comp_ModelData
import Definitions.hex_2e.hex_09.Def_Comp_Objective
import Definitions.hex_b8.hex_95.Def_Comp_QualitativeAlmostFinset
import Definitions.hex_3a.hex_24.Def_Comp_QualitativeLimitReach
import Definitions.hex_6b.hex_4f.Def_Comp_HideOrRunQ
import Theorems.hex_4a.hex_3d.Thm_Comp_HideOrRun_hr_LF
import Theorems.hex_69.hex_b3.Thm_Comp_HideOrRun_hr_AF
import Theorems.hex_ae.hex_84.Thm_Comp_CsgQ_castIcc_coe
import Theorems.hex_20.hex_65.Thm_Comp_CsgQ_coe_supportF
import Theorems.hex_d0.hex_dc.Thm_Comp_CsgQ_mem_aF
import Theorems.hex_97.hex_ad.Thm_Comp_CsgQ_mem_apre1F
import Theorems.hex_27.hex_89.Thm_Comp_CsgQ_mem_bF
import Theorems.hex_a3.hex_ee.Thm_Comp_CsgQ_mem_gStepF
import Theorems.hex_34.hex_9d.Thm_Comp_CsgQ_mem_lpre1F
import Theorems.hex_c5.hex_c8.Thm_Comp_CsgQ_mem_pre1F
import Theorems.hex_a8.hex_be.Thm_Comp_CsgQ_mem_supportF
import Theorems.hex_06.hex_df.Thm_Comp_MatrixGameQ_toMatrixGame_A
import Theorems.hex_6a.hex_61.Thm_Comp_ModelData_mem_enabled1
import Theorems.hex_eb.hex_f8.Thm_Comp_ModelData_mem_enabled2
import Theorems.hex_a3.hex_6b.Thm_Comp_ModelData_padFin1_mem
import Theorems.hex_71.hex_18.Thm_Comp_ModelData_padFin2_mem
import Theorems.hex_7d.hex_f4.Thm_Comp_ModelData_toCsgQ_K
attribute [local simp] Comp.CsgQ.castIcc_coe
attribute [local simp] Comp.CsgQ.coe_supportF
attribute [local simp] Comp.CsgQ.mem_aF
attribute [local simp] Comp.CsgQ.mem_apre1F
attribute [local simp] Comp.CsgQ.mem_bF
attribute [local simp] Comp.CsgQ.mem_gStepF
attribute [local simp] Comp.CsgQ.mem_lpre1F
attribute [local simp] Comp.CsgQ.mem_pre1F
attribute [local simp] Comp.CsgQ.mem_supportF
attribute [local simp] Comp.MatrixGameQ.toMatrixGame_A
attribute [local simp] Comp.ModelData.mem_enabled1
attribute [local simp] Comp.ModelData.mem_enabled2
attribute [local simp] Comp.ModelData.padFin1_mem
attribute [local simp] Comp.ModelData.padFin2_mem
attribute [local simp] Comp.ModelData.toCsgQ_K



set_option autoImplicit true
set_option linter.hashCommand false
open Comp
open Csg
open Comp.HideOrRun
namespace Comp.HideOrRun
theorem _root_.solution :
    HR.live ∈ (game.toCSG game_wf).LF ↑target ∧
      HR.live ∉ (game.toCSG game_wf).AF ↑target := by
  refine ⟨?_, ?_⟩
  · rw [hr_LF]
    simp [winning]
  · rw [hr_AF]
    simp [target]
end Comp.HideOrRun

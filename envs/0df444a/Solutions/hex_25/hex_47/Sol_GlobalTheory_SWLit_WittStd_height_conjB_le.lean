-- Prove2me | solution 1 for GlobalTheory.SWLit.WittStd.height_conjB_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:17:14.184305+00:00
-- url     : https://prove2.me/submissions/60b0c49f-bd9e-4ff1-9531-eecfb894cb18

import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsWeilFormulas
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarVectorScalingIdele
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_9a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactFundamentalSet
import Theorems.hex_28.hex_9c.Thm_GlobalTheory_SWLit_WittStd_opNorm_le_one
import Theorems.hex_83.hex_12.Thm_GlobalTheory_SWLit_WittStd_bc_val
import Theorems.hex_a7.hex_e8.Thm_GlobalTheory_SWLit_WittStd_piInf_eq
import Theorems.hex_8b.hex_b4.Thm_GlobalTheory_SWLit_WittStd_conjB_val
import Theorems.hex_1b.hex_44.Thm_GlobalTheory_SWLit_WittStd_conjB_inv
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_b8.hex_7f.Thm_GlobalTheory_AdelicU_heightGL_eq_one_iff
import Theorems.hex_1a.hex_9a.Thm_GlobalTheory_AdelicU_htOf_eq_one
import Theorems.hex_9a.hex_df.Thm_GlobalTheory_AdelicU_normFin_le_iff
import Theorems.hex_09.hex_40.Thm_GlobalTheory_AdelicU_normInf_le_iff
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory.SWLit
open GlobalTheory GlobalTheory.SWLit GlobalTheory.SWLit.WittStd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E} (T : GL (Fin (n + n)) E)
namespace GlobalTheory.SWLit.WittStd
theorem _root_.solution {g : UA σ J₂} (hg : g ∈ stdK σ T) : heightGL F (conjB σ T g) ≤ 1 := by
  have hg' : g⁻¹ ∈ stdK σ T := inv_mem hg
  refine le_of_eq ((heightGL_eq_one_iff F).2 ⟨fun w => ?_, fun v => ?_⟩)
  · have e1 : ((Formalism.UG.bc (compInf F E w)) (conjB σ T g))⁻¹ = Formalism.UG.bc (compInf F E w) (conjB σ T g⁻¹) := by
      rw [← map_inv, conjB_inv]
    refine htOf_eq_one.2 ⟨(normInf_le_iff F w).2 fun τ => ?_, (normInf_le_iff F w).2 fun τ => ?_⟩
    · rw [bc_val, Matrix.map_map, conjB_val, ← piInf_eq]
      exact opNorm_le_one (hg.2 w τ)
    · rw [e1, bc_val, Matrix.map_map, conjB_val, ← piInf_eq]
      exact opNorm_le_one (hg'.2 w τ)
  · have e1 : ((Formalism.UG.bc (compFin F E v)) (conjB σ T g))⁻¹ = Formalism.UG.bc (compFin F E v) (conjB σ T g⁻¹) := by
      rw [← map_inv, conjB_inv]
    refine htOf_eq_one.2 ⟨(normFin_le_iff F v).2 fun i j => ?_, (normFin_le_iff F v).2 fun i j => ?_⟩
    · rw [bc_val, Matrix.map_apply, conjB_val]
      exact absFin_le_one_of_mem_intLoc (hg.1 v i j).1
    · rw [e1, bc_val, Matrix.map_apply, conjB_val]
      exact absFin_le_one_of_mem_intLoc (hg'.1 v i j).1
end GlobalTheory.SWLit.WittStd

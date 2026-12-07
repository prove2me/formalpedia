-- Prove2me | solution 1 for GlobalTheory.T.unipotent_det_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:51:54.696145+00:00
-- url     : https://prove2.me/submissions/2f7f3e7e-dab0-40f7-801a-8dc189428b41

import Mathlib
import Definitions.hex_43.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentDetEqOne
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_97.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentDetEqOneStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_a6.hex_62.Thm_GlobalTheory_ThKLiftCusp_det_eq_one_of_mem_unipSp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (d : ℕ) (W : Spc F E d) (j : ℕ) (Y : Matrix (Fin d) (Fin j) E),
    ∀ n ∈ GlobalTheory.ThKLiftCusp.unipSp σ W Y, Matrix.GeneralLinearGroup.det n.1 = 1 := by
  first | exact @GlobalTheory.ThKLiftCusp.det_eq_one_of_mem_unipSp | exact GlobalTheory.ThKLiftCusp.det_eq_one_of_mem_unipSp | (intros; apply GlobalTheory.ThKLiftCusp.det_eq_one_of_mem_unipSp <;> assumption)
end _root_.GlobalTheory.T

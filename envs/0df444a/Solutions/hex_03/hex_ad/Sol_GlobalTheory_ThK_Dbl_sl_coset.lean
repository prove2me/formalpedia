-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.sl_coset
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:38:17.994482+00:00
-- url     : https://prove2.me/submissions/5436d3df-16cc-4234-8477-c5c93efeaf36

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
import Theorems.hex_9f.hex_60.Thm_GlobalTheory_SchwartzBox_sb_box
import Theorems.hex_b6.hex_fc.Thm_GlobalTheory_ThK_Dbl_coset_split
import Theorems.hex_f9.hex_0e.Thm_GlobalTheory_ThK_Dbl_sl_tensor
import Theorems.hex_7f.hex_79.Thm_GlobalTheory_ThK_Dbl_slice_decay
import Theorems.hex_f7.hex_99.Thm_GlobalTheory_ThK_Dbl_summable_decay
import Theorems.hex_02.hex_f0.Thm_GroundTheory_Automorphic_GJMatrix_adelicFourierPi_schwartzBruhatTensorPi
import Theorems.hex_37.hex_f4.Thm_GroundTheory_Automorphic_GJMatrix_finiteFourierPi_mem
import Theorems.hex_12.hex_bc.Thm_GroundTheory_Automorphic_GJMatrix_finiteFourierPi_smul
import Theorems.hex_f0.hex_48.Thm_GroundTheory_Automorphic_GJMatrix_finiteTensor_mem
import Theorems.hex_41.hex_80.Thm_GroundTheory_Automorphic_GJMatrix_schwartzBruhatTensorPi_mem
import Theorems.hex_a9.hex_48.Thm_GroundTheory_Global_cosetIndicator_mem_finiteSchwartzBruhat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open GroundTheory.Automorphic.GJMatrix GroundTheory.Global
theorem solution (f : 𝓢(κ ⊕ κ → mixedEmbedding.mixedSpace F, ℂ)) (J) (b : κ ⊕ κ → Af F) :
    (∀ a, sl a (schwartzBruhatTensorPi f (finiteTensor fun i => cosetIndicator J (b i))) ∈ schwartzBruhatPi F κ) ∧
    Summable fun ξ : κ ⊕ κ → F => adelicFourierPi F
      (sl (rt (ξ ∘ .inl)) (schwartzBruhatTensorPi f (finiteTensor fun i => cosetIndicator J (b i)))) (rt (ξ ∘ .inr)) := by
  have m : ∀ c : κ → Af F, finiteTensor (fun i => cosetIndicator J (c i)) ∈ finiteSchwartzBruhatPi F := fun c =>
    finiteTensor_mem fun i => cosetIndicator_mem_finiteSchwartzBruhat J (c i)
  refine ⟨fun a => ?_, (summable_decay _ (slice_decay (mixedFourierPiSchwartz F) f)
      (GlobalTheory.SchwartzBox.sb_box (m fun i => b (.inl i) - b (.inr i)) (finiteFourierPi_mem (m fun i => b (.inr i))))).congr
      fun ξ => ?_⟩
  · rw [sl_tensor, coset_split]
    exact schwartzBruhatTensorPi_mem _ (Submodule.smul_mem _ _ (m _))
  · rw [sl_tensor, coset_split, adelicFourierPi_schwartzBruhatTensorPi, finiteFourierPi_smul]
    rfl

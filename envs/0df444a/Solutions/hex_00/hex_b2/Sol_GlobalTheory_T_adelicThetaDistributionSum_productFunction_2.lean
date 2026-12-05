-- Prove2me | solution 2 for GlobalTheory.T.adelicThetaDistributionSum_productFunction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T13:09:12.007717+00:00
-- url     : https://prove2.me/submissions/5b51f68b-2dab-4df5-b3fc-32e62f0a89a7

import Mathlib
import Definitions.hex_c8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaDistributionSumProductFunction
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_22.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaDistributionSumProductFunctionStatement
import Theorems.hex_1e.hex_2c.Thm_GlobalTheory_ThetaBox_thetaSum_boxFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ κ' : Type) [Fintype κ] [Fintype κ'], ∀ φ₁ ∈ schA F κ, ∀ φ₂ ∈ schA F κ', thetaSum F (boxFun φ₁ φ₂) = thetaSum F φ₁ * thetaSum F φ₂ := by
  first
  | exact (fun F Field F NumberField F κ κ' Fintype κ Fintype κ' => (GlobalTheory.ThetaBox.thetaSum_boxFun F _ F _ F κ κ' _ κ _ κ'))
  | (intros; exact (fun F Field F NumberField F κ κ' Fintype κ Fintype κ' => (GlobalTheory.ThetaBox.thetaSum_boxFun F _ F _ F κ κ' _ κ _ κ')))
  | (apply GlobalTheory.ThetaBox.thetaSum_boxFun <;> first | assumption | infer_instance)

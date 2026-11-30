-- Prove2me | solution 1 for GlobalTheory.IwaFam.ordVec_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:07:21.154234+00:00
-- url     : https://prove2.me/submissions/1dbf5319-41b3-4e52-b5a6-a76f706b8999

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_80.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleAdelicMatrixFamilyOrdersFiniteStatement
import Definitions.hex_5e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculusStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
import Definitions.hex_e3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionAdmissibleFamily
import Theorems.hex_ba.hex_8b.Thm_GlobalTheory_IwaFam_unimod_pull
import Theorems.hex_b5.hex_a7.Thm_GlobalTheory_T_functionFieldPlaceOrder_calculus
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
open GlobalTheory GlobalTheory.IwaFam
open Matrix
variable {k F : Type} [Field k] [Field F] [Algebra k F]
namespace GlobalTheory.IwaFam
theorem _root_.solution {E : Type} [Field E] [Algebra k E] [Algebra F E] (ρ : Place k E → Place k F) (hρ : IsRes ρ)
    {n : ℕ} (u g h : Place k F → Matrix (Fin n) (Fin n) F) (hu : ∀ v, Unimod v (u v)) (p : Place k E) (w : Fin n → E) :
    ordVec p (pullAd ρ (fun v => u v * g v * h v) p *ᵥ w) = ordVec p (pullAd ρ g p *ᵥ ((h (ρ p)).map (algebraMap F E) *ᵥ w)) := by
  obtain ⟨-, -, -, -, -, -, -, -, hnrm, -⟩ := GlobalTheory.T.functionFieldPlaceOrder_calculus k E p
  simp only [pullAd, Matrix.map_mul]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [ordVec, hnrm _ _ _ (unimod_pull ρ hρ p _ (hu (ρ p)))]
end GlobalTheory.IwaFam

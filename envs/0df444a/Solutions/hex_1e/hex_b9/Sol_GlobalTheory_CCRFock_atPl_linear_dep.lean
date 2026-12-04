-- Prove2me | solution 1 for GlobalTheory.CCRFock.atPl_linear_dep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:56:59.9228+00:00
-- url     : https://prove2.me/submissions/4d9f1059-bccb-4325-922a-c3c752e75cec

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_02.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockMapOfCanonicalCommutationRelations
import Definitions.hex_ac.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingOperatorsPolynomialEvalPderiv
import Definitions.hex_08.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfMapPderivEqAndMapOneNeZero
import Definitions.hex_e0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHeisenbergOperatorOfCoordsEqSumMulLeftPderiv
import Definitions.hex_11.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PderivProdRenameSigmaOfNotMem
import Definitions.hex_6b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineSignMulSelf
import Definitions.hex_2a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockMapOfCanonicalCommutationPlacewiseSignature

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.HoweD
noncomputable section
open GlobalTheory GlobalTheory.CCRFock
open MvPolynomial
namespace GlobalTheory.CCRFock
theorem _root_.solution {W : Type} [Fintype W] [DecidableEq W] {Λ : W → Type} (w : W) :
    ∃ L : Module.End ℂ (MvPolynomial (Λ w) ℂ) →ₗ[ℂ] Module.End ℂ (⨂[ℂ] v : W, MvPolynomial (Λ v) ℂ),
      ∀ A, L A = GlobalTheory.RealLift.atPl (V := fun v : W => MvPolynomial (Λ v) ℂ) w A :=
  ⟨{ toFun := fun A => GlobalTheory.RealLift.atPl (V := fun v : W => MvPolynomial (Λ v) ℂ) w A
     map_add' := fun A B => by
       unfold GlobalTheory.RealLift.atPl
       exact PiTensorProduct.map_update_add
         (fun v : W => (LinearMap.id : MvPolynomial (Λ v) ℂ →ₗ[ℂ] MvPolynomial (Λ v) ℂ)) w A B
     map_smul' := fun c A => by
       unfold GlobalTheory.RealLift.atPl
       exact PiTensorProduct.map_update_smul
         (fun v : W => (LinearMap.id : MvPolynomial (Λ v) ℂ →ₗ[ℂ] MvPolynomial (Λ v) ℂ)) w c A }, fun _ => rfl⟩
end GlobalTheory.CCRFock

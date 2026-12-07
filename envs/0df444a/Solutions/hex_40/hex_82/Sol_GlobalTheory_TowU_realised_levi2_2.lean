-- Prove2me | solution 2 for GlobalTheory.TowU.realised_levi2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:15:31.809254+00:00
-- url     : https://prove2.me/submissions/11ce4c45-4245-447c-9875-0aaf7770b804

import Mathlib
import Definitions.hex_8c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DblActId
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzLeviInverseTranspose
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_09.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDarbouxOperatorsLeviAndDouble
import Theorems.hex_41.hex_be.Thm_GlobalTheory_TowU_LeviModel_isOp2_levi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.TowU
open GlobalTheory.AdelicSvN GlobalTheory.AdelicSvNLevi
open GlobalTheory.TowU.LeviModel
namespace GlobalTheory.TowU
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ], ∀ A : Matrix κ κ F, IsUnit A.det →
    ∃ (S : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ → AF F) → ℂ)) (S' : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ → AF F) → ℂ)),
      IsOp2 ψ (GlobalTheory.AdelicSvN.act (Matrix.fromBlocks A 0 0 (A⁻¹)ᵀ)) S S' :=
  fun _ _ _ ψ _ _ _ _ A hA => ⟨_, _, isOp2_levi ψ A hA⟩
end GlobalTheory.TowU

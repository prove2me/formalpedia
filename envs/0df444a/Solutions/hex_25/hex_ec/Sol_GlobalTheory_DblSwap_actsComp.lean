-- Prove2me | solution 1 for GlobalTheory.DblSwap.actsComp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:02:20.128987+00:00
-- url     : https://prove2.me/submissions/b2dee653-9d05-4a92-998d-a42b38fc27b9

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_c4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryElementActsLocalOperatorAtPlaceStatement
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroComplementaryAdelicSchwartzFunction
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_99.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdempotentConjugationSignStatement
import Definitions.hex_28.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeylElementDoubledStatement
import Definitions.hex_08.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelLocalGoodPlaceStatement
import Definitions.hex_f3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGlEmbeddingTheta
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DblSwap
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.DblSwap
theorem _root_.solution (v : Pl F) {κ : Type} [Fintype κ] {T₁ T₂ : ((κ → AF F) → ℂ) → (κ → AF F) → ℂ}
    (hT₂ : ∀ f ∈ schA F κ, T₂ f ∈ schA F κ) {φ φ₁ φ₂ : (κ → Fv F v) → ℂ}
    (h₂ : Acts (evFin F v) T₂ φ φ₁) (h₁ : Acts (evFin F v) T₁ φ₁ φ₂) :
    Acts (evFin F v) (fun f => T₁ (T₂ f)) φ φ₂ := by
  intro r hr
  have e := h₂ r hr
  have hr₁ : Rest (evFin F v) φ₁ r := ⟨hr.1, e ▸ hT₂ _ hr.2⟩
  show T₁ (T₂ _) = _
  rw [e, h₁ r hr₁]
end GlobalTheory.DblSwap

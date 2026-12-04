-- Prove2me | solution 1 for GlobalTheory.diagLagrangian_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:01:56.917159+00:00
-- url     : https://prove2.me/submissions/ff4f7f7e-4727-438b-ab41-eee9af18508d

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Theorems.hex_18.hex_ab.Thm_GlobalTheory_DiagForm_lDiag_adm
import Theorems.hex_50.hex_56.Thm_GlobalTheory_DiagForm_lDiag_schr
import Theorems.hex_19.hex_87.Thm_GlobalTheory_DiagForm_exists_lDiag_ne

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
open MeasureTheory
noncomputable section
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ) (κ : Type) [Fintype κ],
    ∃ l : ((κ ⊕ κ → AF F) → ℂ) →ₗ[ℂ] ℂ, l ∈ (adeleClass F).adm (κ ⊕ κ) ∧
      (∀ (x y : κ → AF F), ∀ φ ∈ schA F (κ ⊕ κ), l (schr ψ (Sum.elim x x, Sum.elim y (-y)) φ) = l φ) ∧
      ∃ φ ∈ schA F (κ ⊕ κ), l φ ≠ 0 := by
  intro F _ _ ψ κ _
  exact ⟨DiagForm.lDiag F κ, DiagForm.lDiag_adm, fun x y φ hφ => DiagForm.lDiag_schr ψ x y hφ,
    DiagForm.exists_lDiag_ne⟩
end GlobalTheory

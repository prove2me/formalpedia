-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdelicChar.exists_isCharAF_of_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:06:35.71155+00:00
-- url     : https://prove2.me/submissions/37f93cd0-c26c-40f9-9d0d-e363da2e8e07

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_04.hex_78.Def_Formalism_UnipotentAdelicQuotients_StdAdditiveCharExists
import Definitions.hex_90.hex_ef.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_BridgeStdAddChar
import Definitions.hex_e3.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_ExistsIsCharAFOfStd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicChar
namespace GlobalTheory.CompanionTheory.AdelicChar
theorem _root_.solution :
    HeckeCharacterZeroLocus.StdAdditiveCharExists → ∀ (F : Type) [Field F] [NumberField F], NumberField.IsTotallyReal F →
      ∃ ψ, IsCharAF F ψ := by
  intro h F _ _ hF
  obtain ⟨ψ, h1, h2, h3, h4, -⟩ := h F hF
  exact ⟨ψ, h1, h2, h3, h4⟩
end GlobalTheory.CompanionTheory.AdelicChar

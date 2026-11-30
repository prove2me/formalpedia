-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.T_lead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:31:41.685135+00:00
-- url     : https://prove2.me/submissions/990c9e88-eb3c-4e43-869d-8f1f99789306

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_56.hex_11.Thm_Formalism_WachCohomologyFacts_LaurentOrder_T_ord
import Theorems.hex_9c.hex_84.Thm_Formalism_WachCohomologyFacts_LaurentOrder_T_coeff
import Theorems.hex_58.hex_87.Thm_Formalism_WachCohomologyFacts_LaurentOrder_T_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WachCohomologyFacts.TopB
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.LaurentOrder
variable {k : Type} [Field k]
variable {ℓ : ℕ} (P : PsiData k ℓ)
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution (hℓ : 3 ≤ ℓ) {b : ℤ} {x : LaurentSeries k} (hx : Ord b x) (hψ : P.ψ x = 0) :
    Ord (cb ℓ b) (P.γ x - x) ∧ (P.γ x - x).coeff (cb ℓ b) = κ P b * x.coeff b := by
  unfold cb κ
  split_ifs with h
  · exact T_zero P hℓ h hx hψ
  · exact ⟨T_ord P hx, T_coeff P hx⟩
end Formalism.WachCohomologyFacts.LaurentOrder

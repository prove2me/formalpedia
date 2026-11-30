-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.psi_order_zero_of_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:36:00.657813+00:00
-- url     : https://prove2.me/submissions/70b8fd6f-80c4-444c-bc25-b16ddba66627

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent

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
theorem _root_.solution {c : ℤ} (h1 : 2 - (ℓ : ℤ) ≤ c) (h2 : c ≤ 1) {x : LaurentSeries k} (hx : Ord c x) :
    Ord 0 (P.ψ x) := by
  have : P.ψ x ∈ P.ψ '' {x | Ord c x} := ⟨x, hx, rfl⟩
  rw [P.ψ_low c h1 h2] at this
  exact this
end Formalism.WachCohomologyFacts.LaurentOrder

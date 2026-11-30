-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord__neg_e198a3f9092c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:44:23.346486+00:00
-- url     : https://prove2.me/submissions/11796e6b-2ea9-4bb5-81ee-2f5779009f5c

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_ed.hex_49.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_mul
import Theorems.hex_ec.hex_d1.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord___7469cc7a2bf9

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
theorem _root_.solution {b : ℤ} (m : ℤ) {x : LaurentSeries k} (hx : Ord b x) :
    Ord (b - ℓ * m) (Φ P (-m) * x) := by
  have := ord_mul (ord_Φ P (-m)) hx
  have e : (ℓ : ℤ) * -m + b = b - ℓ * m := by ring
  rw [e] at this
  exact this
end Formalism.WachCohomologyFacts.LaurentOrder

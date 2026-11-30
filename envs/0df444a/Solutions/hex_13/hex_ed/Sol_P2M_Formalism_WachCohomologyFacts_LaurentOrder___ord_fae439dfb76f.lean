-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder___ord_fae439dfb76f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:45:23.522799+00:00
-- url     : https://prove2.me/submissions/e5eafbd7-ed99-4804-af61-f352a0b7016f

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_45.hex_97.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_add
import Theorems.hex_c3.hex_be.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_mono
import Theorems.hex_56.hex_11.Thm_Formalism_WachCohomologyFacts_LaurentOrder_T_ord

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
theorem _root_.solution {j : ℤ} {x : LaurentSeries k} (hx : Ord j x) : Ord j (P.γ x) := by
  have := ord_add (ord_mono (T_ord P hx) (by omega)) hx
  rwa [sub_add_cancel] at this
end Formalism.WachCohomologyFacts.LaurentOrder

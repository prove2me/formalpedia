-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder____ne_402086679711
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:04:48.381462+00:00
-- url     : https://prove2.me/submissions/41122ef5-0055-45db-b0b6-532f20cef28c

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_c3.hex_be.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_mono
import Theorems.hex_c0.hex_1f.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___surj_5a40e5a1ff46
import Theorems.hex_ab.hex_6d.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_one
import Theorems.hex_69.hex_0d.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___coeff0_0faf5a4b2550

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
theorem _root_.solution (hℓ : 1 ≤ ℓ) : ψ₁ P ≠ 0 := by
  obtain ⟨y, hy, e⟩ := ψ_surj P (c := 1) (by omega) le_rfl (ord_one (k := k))
  have := ψ_coeff0 P hℓ (ord_mono hy (by norm_num))
  rw [e, hy 0 (by norm_num), zero_add, HahnSeries.coeff_one, if_pos rfl] at this
  intro h
  rw [h, mul_zero] at this
  exact one_ne_zero this
end Formalism.WachCohomologyFacts.LaurentOrder

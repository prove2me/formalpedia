-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.coeff_mul_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:45:35.357082+00:00
-- url     : https://prove2.me/submissions/dfabc321-afc7-447b-b736-b8c5e81c98c4

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_f9.hex_a9.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_succ
import Theorems.hex_78.hex_17.Thm_Formalism_WachCohomologyFacts_LaurentOrder_le_order_of_ord
import Theorems.hex_ed.hex_49.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_mul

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
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution {i j : ℤ} {x y : LaurentSeries k} (hx : Ord i x) (hy : Ord j y) :
    (x * y).coeff (i + j) = x.coeff i * y.coeff j := by
  by_cases hxi : x.coeff i = 0
  · rw [hxi, zero_mul]
    exact ord_mul (ord_succ hx hxi) hy (i + j) (by omega)
  by_cases hyj : y.coeff j = 0
  · rw [hyj, mul_zero]
    exact ord_mul hx (ord_succ hy hyj) (i + j) (by omega)
  have hx0 : x ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hxi
  have hy0 : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hyj
  have ex : x.order = i := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hxi) (le_order_of_ord hx0 hx)
  have ey : y.order = j := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hyj) (le_order_of_ord hy0 hy)
  have := HahnSeries.coeff_mul_order_add_order x y
  rw [ex, ey] at this
  rw [this, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ex, ey]
end Formalism.WachCohomologyFacts.LaurentOrder

-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.smul_eq_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:57:09.062558+00:00
-- url     : https://prove2.me/submissions/30a7084a-67b5-4d4b-b889-1d405817a71b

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
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution (r : k) (x : LaurentSeries k) : r • x = HahnSeries.single 0 r * x := by
  ext i
  have := HahnSeries.coeff_single_mul_add (r := r) (x := x) (a := i) (b := (0 : ℤ))
  rw [add_zero] at this
  rw [HahnSeries.coeff_smul, this, smul_eq_mul]
end Formalism.WachCohomologyFacts.LaurentOrder

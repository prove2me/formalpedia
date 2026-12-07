-- Prove2me | solution 2 for Formalism.WachCohomologyFacts.LaurentOrder.smul_eq_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:33:04.588067+00:00
-- url     : https://prove2.me/submissions/4ef93ea3-b6a2-4889-a193-f86f0bbaef6f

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
theorem solution (r : k) (x : LaurentSeries k) : r • x = HahnSeries.single 0 r * x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LC.LemmaDSkeleton4_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T08:02:27.301186+00:00
-- url     : https://prove2.me/submissions/efdd16f0-b6a8-4546-9c28-4294d3df318a

import Definitions.hex_e3.hex_a6.Def_Formalism_PieriBlockIdeals_StatementLC
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_1e.hex_53.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_MeasureSwapInvariant
import Theorems.hex_aa.hex_2a.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_skeleton_third_form_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LC
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample

theorem solution (h : ColumnsFromPieri) : LemmaDSkeleton4 := by
  intro O K V P q _ _ _ _ _ _ _ _ _ _ S B n w lam2 DelL xi lam l e i' hl hunit hw hle hC hG hnd hst hpieri
    hdom hexp ν hsum hν v hvd hvw
  exact depth_skeleton_third_form_holds O K V P q S B n w lam2 DelL xi lam l e i' hl hunit
    ⟨hw, hle, hC, hG, hnd, hst, hpieri, h K P S.W q S.EW n lam2 hpieri, hdom, hexp⟩ ν hsum hν v hvd hvw


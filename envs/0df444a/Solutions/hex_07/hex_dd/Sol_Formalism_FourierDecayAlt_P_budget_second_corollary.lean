-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.budget_second_corollary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T17:02:01.173796+00:00
-- url     : https://prove2.me/submissions/29856f96-44b9-403d-bd61-59008b096e2e

import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_f9.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BudgetTopConvergence
import Theorems.hex_93.hex_b9.Thm_Formalism_FourierDecayAlt_P_Ux7_budget_second_corollary_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
open Formalism.FourierDecayAlt.P.Ux7
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.U.DerivativeBudgetCount := by
  exact budget_second_corollary_holds
end Formalism.FourierDecayAlt.P

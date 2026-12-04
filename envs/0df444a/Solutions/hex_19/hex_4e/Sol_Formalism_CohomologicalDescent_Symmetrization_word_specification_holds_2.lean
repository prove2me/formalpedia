-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.word_specification_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:11:16.475233+00:00
-- url     : https://prove2.me/submissions/489d101d-0e3b-46f8-b11e-ae3a7483ef62

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_63.hex_c9.Thm_Formalism_CohomologicalDescent_Symmetrization_word_products_of_content

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : WordSpec := by
  intro k V P R _ _ _ _ _ S n g
  exact word_products_of_content S g
end Formalism.CohomologicalDescent.Symmetrization

-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.x_lattice_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:20:45.178909+00:00
-- url     : https://prove2.me/submissions/5ebe2d31-1c80-4cbd-aa46-eaa63d579fc9

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_b4.hex_1d.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphy_apply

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
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : XLattice := by
  intro O K R P M _ _ _ _ _ _ _ _ _ _ EM L hL n j z hz g
  rw [jucysMurphy_apply]
  exact L.add_mem (L.sum_mem fun b' _ => hL _ _ _ (hz _)) (L.sum_mem fun j' _ => hz _)
end Formalism.CohomologicalDescent.Symmetrization

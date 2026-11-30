-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.depth_eigen_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:11.011136+00:00
-- url     : https://prove2.me/submissions/697e6a47-52e4-4e55-9626-8f12416c11df

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_0b.hex_57.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_sum_diagFirst_eq_smul
import Theorems.hex_b6.hex_4d.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_equivariant_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : DepthEigen := by
  intro k V P R _ _ _ _ _ _ _ S n z
  rw [LinearMap.sum_apply, Finset.sum_congr rfl fun α _ => ((symMap_equivariant_holds k V P R S n z).2.1 α α), ← map_sum,
    sum_diagFirst_eq_smul, map_smul]
end Formalism.CohomologicalDescent.BinaryFormsExample

-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.depth_orthogonal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:34:57.394949+00:00
-- url     : https://prove2.me/submissions/e4793258-e415-4896-8758-1e0a1f60457b

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_02.hex_34.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_eigen_holds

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
theorem _root_.solution : DepthOrthogonal := by
  intro k V P R _ _ _ _ _ _ _ _ S B h n n' hne z z'
  have h1 : B ((∑ α : P, S.E (Sum.inl α) (Sum.inl α)) (S.mu n z)) (S.mu n' z') =
      B (S.mu n z) ((∑ α : P, S.E (Sum.inl α) (Sum.inl α)) (S.mu n' z')) := by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun α _ => h _ _ _ _
  rw [depth_eigen_holds, depth_eigen_holds, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at h1
  have h2 : ((n' : k) - (n : k)) * B (S.mu n z) (S.mu n' z') = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (by exact_mod_cast (sub_eq_zero.1 h3).symm) hne
  · exact h3
end Formalism.CohomologicalDescent.BinaryFormsExample

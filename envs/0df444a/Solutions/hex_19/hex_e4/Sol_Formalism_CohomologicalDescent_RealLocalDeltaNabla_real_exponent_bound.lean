-- Prove2me | solution 1 for Formalism.CohomologicalDescent.RealLocalDeltaNabla.real_exponent_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:14:49.792593+00:00
-- url     : https://prove2.me/submissions/1a127ea6-c54d-4dd2-b609-029fe40b8794

import Definitions.hex_18.hex_af.Def_Formalism_PieriBlockIdeals_LocalFaithfullyFlat
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Definitions.hex_0f.hex_51.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ExactExponentLatticeIncl
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Theorems.hex_34.hex_30.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_pow_sum_smul_mem_forms_and_min_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial TensorProduct
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.RealLocalDeltaNabla
open Formalism.GradedWeylDivisibility Formalism.UG Formalism.RankGapBounds.JumpSetsAlt Formalism.RankGapBounds.FormsTensorLocalization Formalism.CohomologicalDescent.LA Formalism.CohomologicalDescent.SL2BinomialLattices
namespace Formalism.CohomologicalDescent.RealLocalDeltaNabla
theorem _root_.solution : TheoremARealE := by
  intro hAZ O _ _ _ _ l hl hlO ι _ r n hn ν hν G _ Γ K ρK
  have he := fun i => hAZ (r i) (n i) (hn i) (ν i) (hν i) l hl
  have h := pow_sum_smul_mem_forms_and_min_le O l hl hlO ι r n hn ν _ he G Γ K ρK
  unfold eSum
  exact h
end Formalism.CohomologicalDescent.RealLocalDeltaNabla

-- Prove2me | solution 1 for Formalism.CohomologicalDescent.RealLocalDeltaNabla.padic_localisation_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:00:17.955172+00:00
-- url     : https://prove2.me/submissions/d511e826-c6de-4692-9125-c779f77d695f

import Definitions.hex_18.hex_af.Def_Formalism_PieriBlockIdeals_LocalFaithfullyFlat
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Definitions.hex_0f.hex_51.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ExactExponentLatticeIncl
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Theorems.hex_8e.hex_b6.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_real_localisation_bound
import Theorems.hex_44.hex_12.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_real_localisation_exponent_bound
import Theorems.hex_b9.hex_51.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_finite_over_padic_holds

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
theorem _root_.solution : TheoremAPadicLoc := by
  intro l _ O _ _ _ _ _ hinj ι _ r n hn ν hν G _ Γ K ρK T _ _ _ _ S
  obtain ⟨hloc, hchar, hlO⟩ := finite_over_padic_holds l O hinj
  have hl : l.Prime := Fact.out
  exact ⟨(real_localisation_bound O l hl hlO ι r n hn ν hν G Γ K ρK T S).1,
    fun hAZ => (real_localisation_exponent_bound hAZ O l hl hlO ι r n hn ν hν G Γ K ρK T S).1⟩
end Formalism.CohomologicalDescent.RealLocalDeltaNabla

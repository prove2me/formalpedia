-- Prove2me | solution 1 for Formalism.CohomologicalDescent.RealLocalDeltaNabla.real_lattice_log_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:00:22.849408+00:00
-- url     : https://prove2.me/submissions/87e5f3b5-6f8f-4a8f-a9f8-28f2ce488047

import Definitions.hex_18.hex_af.Def_Formalism_PieriBlockIdeals_LocalFaithfullyFlat
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Definitions.hex_0f.hex_51.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ExactExponentLatticeIncl
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Theorems.hex_9f.hex_4f.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_real_lattice_bound
import Theorems.hex_2c.hex_33.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_exponent_sum_le_holds
import Theorems.hex_35.hex_22.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_exponent_sum_log_bound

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
theorem _root_.solution : TheoremARealLog := by
  intro hAZ O _ _ _ _ l hl hlO ι _ r n hn ν hν lo h hb
  have hlog : 0 ≤ Real.log l := Real.log_nonneg (by exact_mod_cast hl.one_lt.le)
  have hE := (exponent_sum_log_bound ι r n ν hν l hl lo h hb).1
  have hle : exSum r n hn ν l ≤ eSum r n ν l := exponent_sum_le_holds hAZ ι r n hn ν hν l hl
  have h1 : ((exSum r n hn ν l : ℕ) : ℝ) * Real.log l ≤
      ∑ i, ((r i).choose 2 : ℝ) * Real.log (h i) :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hlog) hE
  refine ⟨h1, fun G _ Γ K ρK => le_trans (mul_le_mul_of_nonneg_right ?_ hlog) h1⟩
  exact_mod_cast (real_lattice_bound O l hl hlO ι r n hn ν hν G Γ K ρK).2
end Formalism.CohomologicalDescent.RealLocalDeltaNabla

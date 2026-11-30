-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.valuation_unit_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:34:37.857851+00:00
-- url     : https://prove2.me/submissions/e509db28-1432-4868-a38b-609476e18ee1

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample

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
theorem _root_.solution : ValuationUnit := by
  intro O _ l hl hO D hD
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨m, hm⟩ := (padicValInt_dvd (p := l) D)
  have hnd : ¬ (l : ℤ) ∣ m := by
    rintro ⟨m', rfl⟩
    have h1 : (l : ℤ) ^ (padicValInt l D + 1) ∣ D := ⟨m', by rw [pow_succ, mul_assoc]; exact hm⟩
    rcases (padicValInt_dvd_iff (p := l) _ D).1 h1 with h2 | h2
    · exact hD h2
    · omega
  refine ⟨(m : O), hO m hnd, ?_⟩
  conv_lhs => rw [hm]
  push_cast
  ring
end Formalism.CohomologicalDescent.BinaryFormsExample

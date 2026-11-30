-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E4.secs_cons_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:08:56.579051+00:00
-- url     : https://prove2.me/submissions/cd31ddc6-bad1-41f8-8eb0-84a10d0e81ed

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E4
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E4
theorem _root_.solution (d : Deg k) (s : R) (ts : List (Deg k × R)) :
    secs ((d, s) :: ts) ≤ Ideal.span {s} ⊔ secs ts := by
  refine Ideal.span_le.mpr ?_
  rintro x ⟨d', hx⟩
  rcases List.mem_cons.mp hx with h | h
  · have : x = s := congrArg Prod.snd h
    subst this
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)
  · exact Ideal.mem_sup_right (Ideal.subset_span ⟨d', h⟩)
end Formalism.MainNotions.V.Pf.V2.Calc.E4

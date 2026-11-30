-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.Std.span_add_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:11:49.563168+00:00
-- url     : https://prove2.me/submissions/53590966-92f8-4530-85ca-bf4c93d539ef

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin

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
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}
namespace Formalism.MainNotions.V.Pf.V2.Calc
namespace Std
theorem _root_.solution [IsLocalRing B] (h : Std 𝒜) (m : Deg k) (i : Fin k) (hm : 0 ≤ m) :
    Ideal.span (𝒜 (m + e i) : Set R) ≤
      Ideal.span (𝒜 m : Set R) * Ideal.span (𝒜 (e i) : Set R) := by
  rw [Ideal.span_le, h.gen m i hm]
  intro x hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    exact Ideal.mul_mem_mul (Ideal.subset_span ha) (Ideal.subset_span hb)
  · intro a b ha hb
    exact Ideal.add_mem _ ha hb
end Std
end Formalism.MainNotions.V.Pf.V2.Calc

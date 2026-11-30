-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E1.sum_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:09:59.560742+00:00
-- url     : https://prove2.me/submissions/3ed98d1c-c56f-41a8-acd8-cad9a11010d3

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence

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
open Formalism.MainNotions.V.Pf.V2.Calc.E1
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E1
theorem _root_.solution (F : GMod B R k) (h : DirectSum.IsInternal F.gr) (x : F.M) :
    ∃ S : Finset (Deg k), ∑ m ∈ S, cmp F h x m = x := by
  classical
  let _ := h.chooseDecomposition
  exact ⟨_, DirectSum.sum_support_decompose F.gr x⟩
end Formalism.MainNotions.V.Pf.V2.Calc.E1

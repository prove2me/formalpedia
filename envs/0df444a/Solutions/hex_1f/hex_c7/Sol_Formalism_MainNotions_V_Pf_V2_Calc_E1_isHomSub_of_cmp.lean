-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E1.isHomSub_of_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:19:21.478233+00:00
-- url     : https://prove2.me/submissions/f655ecb7-871c-4521-b736-a5d03c8e0704

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence
import Theorems.hex_32.hex_e7.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_sum_cmp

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
theorem _root_.solution (F : GMod B R k) (h : DirectSum.IsInternal F.gr) (N : Submodule R F.M)
    (hN : ∀ x ∈ N, ∀ m, cmp F h x m ∈ N) : F.IsHomSub N := by
  apply le_antisymm
  · intro x hx
    obtain ⟨S, hS⟩ := sum_cmp F h x
    rw [← hS]
    exact Submodule.sum_mem _ (fun m _ => Submodule.subset_span ⟨hN x hx m, m, cmp_mem F h x m⟩)
  · exact Submodule.span_le.2 (fun x hx => hx.1)
end Formalism.MainNotions.V.Pf.V2.Calc.E1

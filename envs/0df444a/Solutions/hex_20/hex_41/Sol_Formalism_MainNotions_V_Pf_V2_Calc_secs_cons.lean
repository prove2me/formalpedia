-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.secs_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:21:35.63412+00:00
-- url     : https://prove2.me/submissions/d4a7ce67-780a-4b06-a4e6-da213bbe8e1e

import Mathlib
import Definitions.hex_fb.hex_c6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityDegreeZero
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr
import Definitions.hex_bd.hex_2d.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_UZGen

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
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution (d : Deg k) (s : R) (ts : List (Deg k × R)) :
    secs ((d, s) :: ts) = Ideal.span {s} ⊔ secs ts := by
  unfold secs
  rw [← Ideal.span_union]
  congr 1
  ext r
  simp only [List.mem_cons, Prod.mk.injEq, Set.mem_ofPred_eq, Set.singleton_union, Set.mem_insert_iff]
  constructor
  · rintro ⟨d', ⟨-, rfl⟩ | h⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨d', h⟩
  · rintro (rfl | ⟨d', h⟩)
    · exact ⟨d, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨d', Or.inr h⟩
end Formalism.MainNotions.V.Pf.V2.Calc

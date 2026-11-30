-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.GMod.quots_gr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:20:48.07263+00:00
-- url     : https://prove2.me/submissions/cda16f64-8233-48a2-bee5-d8b83f51fc22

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
namespace GMod
theorem _root_.solution (ts : List (Deg k × R)) (F : GMod B R k) (m : Deg k) :
    (F.quots ts).gr m = (F.gr m).map ((GMod.quotsMk ts F).restrictScalars B) := by
  induction ts generalizing F with
  | nil =>
    exact (Submodule.map_id _).symm
  | cons p ts ih =>
    obtain ⟨d, s⟩ := p
    have h1 := ih (F.quot s)
    have h3 : (F.quots ((d, s) :: ts)).gr m = ((F.quot s).quots ts).gr m := rfl
    rw [h3, h1]
    exact (Submodule.map_comp ((LinearMap.range (LinearMap.lsmul R F.M s)).mkQ.restrictScalars B)
      ((GMod.quotsMk ts (F.quot s)).restrictScalars B) (F.gr m)).symm
end GMod
end Formalism.MainNotions.V.Pf.V2.Calc

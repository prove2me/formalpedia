-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.chi_single0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:20:53.27849+00:00
-- url     : https://prove2.me/submissions/b66488c5-6bc2-4fee-984b-f4e532241cff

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
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R] (F : GMod B R k)
    (hF : DirectSum.IsInternal F.gr) (β : B) (m : Deg k) :
    chi [((0 : Deg k), algebraMap B R β)] F m =
      ((Module.length B (F.gr m ⧸ LinearMap.range (LinearMap.lsmul B (F.gr m) β))).toNat : ℤ) -
      ((Module.length B (LinearMap.ker (LinearMap.lsmul B (F.gr m) β))).toNat : ℤ) := by
  show ((Module.length B ((F.quot (algebraMap B R β)).gr m)).toNat : ℤ) -
    ((Module.length B ((F.ann (algebraMap B R β) 0).gr m)).toNat : ℤ) = _
  rw [(F.quot0Equiv hF β m).length_eq, (F.ann0Equiv β m).length_eq]
end Formalism.MainNotions.V.Pf.V2.Calc

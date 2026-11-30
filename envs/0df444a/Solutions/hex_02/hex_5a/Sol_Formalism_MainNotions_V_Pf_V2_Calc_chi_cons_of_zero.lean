-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.chi_cons_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:12:17.556043+00:00
-- url     : https://prove2.me/submissions/93bd4533-105e-49b1-8663-9f377acbd864

import Definitions.hex_d6.hex_af.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleIso
import Definitions.hex_1a.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleShift
import Definitions.hex_cb.hex_a4.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerZeroSectionVanishing
import Theorems.hex_f0.hex_dc.Thm_Formalism_MainNotions_V_Pf_V2_Calc_chi_congr
import Theorems.hex_74.hex_27.Thm_Formalism_MainNotions_V_Pf_V2_Calc_chi_shift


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
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution (ts : List (Deg k × R)) (F : GMod B R k) (d : Deg k) (s : R)
    (h : ∀ x : F.M, s • x = 0) (m : Deg k) :
    chi ((d, s) :: ts) F m = chi ts F m - chi ts F (m - d) := by
  simp only [chi]
  rw [chi_congr ts _ _ (GIso.quotOfZero F s h) m, chi_congr ts _ _ (GIso.annOfZero F s d h) m,
    chi_shift]
end Formalism.MainNotions.V.Pf.V2.Calc
